"""Certify a singular map above the largest image of an admitted singular letter."""
import hashlib

from tools.autonomy import forge_lean_certificate as cert
from tools.autonomy import forge_lean_feedback as fb
from tools.autonomy import forge_lean_reentry as reentry


CORE = """
namespace ForgeEvolution
open LinearInputOperatorWords
abbrev Signal := Fin 256

-- Byte x is the output at x. Encoders, decoders and probes use the same format.
def lookup {m n : Nat} [NeZero n] (v : Nat) (x : Fin m) : Fin n :=
  Fin.ofNat n ((v >>> (8 * x.val)) % 256)

def Fits (cap : Nat) (f : Signal → Signal) : Prop :=
  ∃ enc : Signal → Fin cap, ∃ dec : Fin cap → Signal, ∀ x, f x = dec (enc x)

def Good (cap : Nat) (f : Signal → Signal) : Prop := Function.Injective f ∨ Fits cap f

theorem good_comp {cap : Nat} {f g : Signal → Signal} (hf : Good cap f) (hg : Good cap g) :
    Good cap (fun x => g (f x)) := by
  rcases hf with hi | ⟨e, d, h⟩
  · rcases hg with hj | ⟨e, d, h⟩
    · exact Or.inl (hj.comp hi)
    · exact Or.inr ⟨fun x => e (f x), d, fun x => h (f x)⟩
  · exact Or.inr ⟨e, fun x => g (d x), fun x => congrArg g (h x)⟩

theorem exceeds_cap {cap : Nat} {f : Signal → Signal}
    (probe : Fin (cap + 1) → Signal) (read : Signal → Fin (cap + 1))
    (h : ∀ i, read (f (probe i)) = i) : ¬ Fits cap f := by
  rintro ⟨e, d, he⟩
  have hi : Function.Injective (fun i => e (probe i)) := by
    intro i j hij
    calc i = read (f (probe i)) := (h i).symm
         _ = read (d (e (probe i))) := congrArg read (he _)
         _ = read (d (e (probe j))) := congrArg (fun a => read (d a)) hij
         _ = read (f (probe j)) := (congrArg read (he _)).symm
         _ = j := h j
  have z := Fintype.card_le_of_injective _ hi
  simp only [Fintype.card_fin] at z
  exact Nat.not_succ_le_self cap z
"""


def packed(values):
    """A bounded data literal whose little-endian bytes are the lookup table."""
    return hex(int.from_bytes(bytes(values), "little"))


def singular_rank_cap(tables):
    """The largest singular image, with 0 for an entirely bijective alphabet."""
    ranks = (len(set(v)) for v in tables.values())
    return max((rank for rank in ranks if rank < 256), default=0)


def letter_proof(index, values, cap):
    name = f"op_{index}"
    definition = f"\ndef {name} : Signal → Signal := lookup {packed(values)}\n"
    image = sorted(set(values))
    if len(image) == 256:
        inverse = [0] * 256
        for x, y in enumerate(values):
            inverse[y] = x
        return definition + f"""
def inverse_{index} : Signal → Signal := lookup {packed(inverse)}
theorem letter_{index} : Good {cap} {name} :=
  Or.inl (Function.LeftInverse.injective (by decide : ∀ x : Signal, inverse_{index} ({name} x) = x))
"""
    indices = {y: j for j, y in enumerate(image)}
    enc = [indices[y] for y in values]
    return definition + f"""
def enc_{index} : Signal → Fin {cap} := lookup {packed(enc)}
def dec_{index} : Fin {cap} → Signal := lookup {packed(image)}
theorem letter_{index} : Good {cap} {name} :=
  Or.inr ⟨enc_{index}, dec_{index}, by decide⟩
"""


def certificate(tables, values, invariant, pair, out):
    """Reconstruct the rank bound, check its witnesses, and emit the kernel obligations."""
    cert.require(tables, "empty alphabet for rank certificate")
    for table in [*tables.values(), values]:
        cert.require(len(table) == 256 and all(type(y) is int and 0 <= y < 256 for y in table),
                     "invalid rank certificate table")
    cap = singular_rank_cap(tables)
    cert.require(invariant == {"kind": "rank_gap", "members": [cap]}
                 and type(invariant["members"][0]) is int, "incorrect singular rank cap")
    outputs = sorted(set(values))
    cert.require(cap < len(outputs) < 256, "candidate does not separate the rank gap")
    cert.require(isinstance(pair, list) and all(type(x) is int for x in pair)
                 and pair == list(reentry.collision(values)), "incorrect candidate collision")
    a, b = pair
    outputs = outputs[:cap + 1]
    probes = [values.index(y) for y in outputs]
    read = [0] * 256
    for i, y in enumerate(outputs):
        read[y] = i

    source = ["import Mathlib.Data.Fintype.Card\nimport Mathlib.Tactic.FinCases\n"
              "set_option maxRecDepth 8192\nset_option maxHeartbeats 5000000\n",
              cert.WORDS.read_text(encoding="utf-8"), CORE]
    n = len(tables)
    source.extend(letter_proof(i, v, cap) for i, v in enumerate(tables.values()))
    source.append(f"\ndef alphabet (i : Fin {n}) : Signal → Signal := match i.val with\n")
    source.extend(f"  | {i} => op_{i}\n" for i in range(n))
    source.append("  | _ => op_0\n")
    source.append(f"\ntheorem alphabet_good (i : Fin {n}) : Good {cap} (alphabet i) := by\n  fin_cases i\n")
    source.extend(f"  · exact letter_{i}\n" for i in range(n))
    source.append(f"""
theorem alphabet_word_good (word : List (Fin {n})) : Good {cap} (run alphabet word) := by
  induction word with
  | nil => exact Or.inl Function.injective_id
  | cons i rest ih =>
    change Good {cap} (fun x => run alphabet rest (alphabet i x))
    exact good_comp (f := alphabet i) (g := run alphabet rest) (alphabet_good i) ih

def candidate : Signal → Signal := lookup {packed(values)}
def probe : Fin {cap + 1} → Signal := lookup {packed(probes)}
def readProbe : Signal → Fin {cap + 1} := lookup {packed(read)}

theorem candidate_probe : ∀ i, readProbe (candidate (probe i)) = i := by decide

theorem candidate_noninjective : ¬ Function.Injective candidate := by
  intro hi
  exact (by decide : ({a} : Signal) ≠ {b}) (hi (by decide : candidate {a} = candidate {b}))

theorem candidate_witness : ¬ Good {cap} candidate := by
  rintro (hi | hs)
  · exact candidate_noninjective hi
  · exact exceeds_cap (cap := {cap}) probe readProbe candidate_probe hs

theorem candidate_not_word (word : List (Fin {n})) : candidate ≠ run alphabet word := by
  intro h
  exact candidate_witness (h ▸ alphabet_word_good word)

theorem candidate_not_macros {{κ : Type*}} (code : κ → List (Fin {n})) (word : List κ) :
    candidate ≠ run (generated alphabet code) word := by
  intro h
  apply candidate_not_word (compile code word)
  funext y
  exact (congrFun h y).trans (run_generated alphabet code word y)
end ForgeEvolution
""")
    names = ["good_comp", "exceeds_cap", *(f"letter_{i}" for i in range(n)),
             "alphabet_good", "alphabet_word_good", "candidate_probe", "candidate_noninjective",
             "candidate_witness", "candidate_not_word", "candidate_not_macros"]
    source.extend(f"#print axioms ForgeEvolution.{name}\n" for name in names)
    out.mkdir(parents=True, exist_ok=True)
    path = out / "Certificate.lean"
    path.write_text("".join(source), encoding="utf-8", newline="\n")
    sha = fb.sha(path)
    fb.write(out / "mapping.json", {
        "status": "GENERATED_PENDING_KERNEL_VERIFICATION", "receipt_count": 1,
        "theorem_count": len(names), "theorems": names,
        "alphabet": [{"id": k, "behavior_sha256": hashlib.sha256(bytes(v)).hexdigest()}
                     for k, v in tables.items()],
        "invariant": invariant, "witness": pair, "probe_inputs": probes, "probe_outputs": outputs,
        "behavior_sha256": hashlib.sha256(bytes(values)).hexdigest(), "certificate_sha256": sha})
    return sha
