"""Independent exhaustive finite check of the Cantor mirror tower."""
from itertools import product


def step(f):
    n = len(f)
    image = set(f)
    reps = tuple(f.index(y) for y in sorted(image))
    fixed = sum(1 << t for t in reps)
    diagonal = sum(1 << x for x, a in enumerate(f) if not (a >> x) & 1)
    cylinder = tuple(a for a in range(1 << n)
                     if (a & fixed) == (diagonal & fixed))
    assert diagonal in cylinder
    assert not image.intersection(cylinder)
    assert len(cylinder) == 1 << (n - len(image))
    free = ((1 << n) - 1) ^ fixed
    assert len({a & free for a in cylinder}) == len(cylinder)
    k = len(cylinder)
    d = cylinder.index(diagonal)
    # Encode (x, A_j) by k*x+j. Lift old set membership along projection.
    def lift(a):
        return sum(((1 << k) - 1) << (k*x) for x in range(n)
                   if (a >> x) & 1)
    lifted = tuple(lift(a) for a in f for _ in cylinder)
    new_reps = tuple(k*t + d for t in reps)
    assert len(lifted) == n*k
    assert len(set(lifted)) == len(image)
    assert len({lifted[t] for t in new_reps}) == len(new_reps)
    assert {lifted[t] for t in new_reps} == set(lifted)
    assert all((k*x + d)//k == x for x in range(n))
    return len(cylinder), len(lifted), len(image)


def main():
    count = 0
    for n in range(5):
        local = 0
        for f in product(range(1 << n), repeat=n):
            step(f)
            local += 1
        count += local
        print(f"n={n}: {local} maps PASS")
    assert count == 66067
    n, m = 3, 1
    generations = [n]
    for _ in range(2):
        n = n * (1 << (n-m))
        generations.append(n)
    assert generations == [3, 12, 24576]
    print(f"PASS: {count} maps; seed sizes {generations}")


if __name__ == "__main__":
    main()
