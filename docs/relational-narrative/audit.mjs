// Reproducible research audit. No external dependencies. Run: node audit.mjs
function audit() {
  const assert=(ok,msg)=>{if(!ok)throw Error(msg)};
  const abs=x=>x<0n?-x:x;
  const gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a};
  const lcm=(a,b)=>a/gcd(a,b)*b;
  const zero=(m,n)=>Array.from({length:m},()=>Array(n).fill(0n));
  const eye=n=>zero(n,n).map((r,i)=>r.map((_,j)=>i===j?1n:0n));
  const trans=A=>A[0].map((_,j)=>A.map(r=>r[j]));
  const mul=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((s,x,i)=>s+x*B[i][j],0n)));
  const sub=(A,B)=>A.map((r,i)=>r.map((x,j)=>x-B[i][j]));
  const scale=(A,k)=>A.map(r=>r.map(x=>x*k));
  const eq=(A,B)=>A.every((r,i)=>r.every((x,j)=>x===B[i][j]));
  function rank(A) {
    const M=A.map(r=>r.slice());let k=0;
    if(!M.length)return 0;
    for(let j=0;j<M[0].length && k<M.length;j++){
      const i=M.findIndex((r,i)=>i>=k&&r[j]!==0n);if(i<0)continue;
      [M[k],M[i]]=[M[i],M[k]];
      for(let a=k+1;a<M.length;a++){
        const p=M[k][j],v=M[a][j];
        if(v===0n)continue;
        M[a]=M[a].map((x,b)=>p*x-v*M[k][b]);
        const g=M[a].reduce(gcd,0n);if(g>1n)M[a]=M[a].map(x=>x/g);
      } k++;
    }return k;
  }
  function rationalRank(rows) {
    return rank(rows.map(row=>{
      const den=row.reduce((s,x)=>lcm(s,x[1]),1n);
      return row.map(([n,d])=>n*(den/d));
    }));
  }
  const report={scope:"Exact finite integer/rational checks; floating point shell comparison. Not a Lean or GR derivation."};
  // Observational quotients: every state, responses under the four-period operations.
  const c=[1,0,-1,0], states=[];
  for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let h=0;h<2;h++)states.push([a,b,h]);
  const obs=([a,b])=>c[a]+c[b];
  const U=([a,b,h])=>[(a+1)%4,b,1-h];
  const V=([a,b,h])=>[a,(b+1)%4,h];
  const F=e=>V(U(e));
  const power=(f,e,n)=>{for(let i=0;i<n;i++)e=f(e);return e};
  const pass=new Set(),active=new Set(),coords=new Set();
  for(const e of states){
    pass.add(Array.from({length:4},(_,k)=>obs(power(F,e,k))).join(","));
    active.add(Array.from({length:16},(_,k)=>obs(power(V,power(U,e,k%4),Math.floor(k/4)))).join(","));
    const q1=(obs(e)-obs(power(U,e,2)))/2,q2=(obs(e)-obs(power(V,e,2)))/2;
    const p1=obs(U(e))-q2,p2=obs(V(e))-q1;
    coords.add([q1,p1,q2,p2].join(","));
  }
  assert(pass.size===9&&active.size===16&&coords.size===16,"observational quotient");
  report.observation={raw:32,current:new Set(states.map(obs)).size,passive:pass.size,active:active.size,coordinates:coords.size};
  // Cat commutator and torus periodic points.
  const A=[[1n,1n],[0n,1n]],B=[[1n,0n],[1n,1n]],Ai=[[1n,-1n],[0n,1n]],Bi=[[1n,0n],[-1n,1n]];
  const comm=mul(mul(mul(A,B),Ai),Bi);
  assert(eq(comm,[[3n,-1n],[1n,0n]]),"commutator");
  let P=eye(2);const periodic=[];
  for(let n=1;n<=8;n++){P=mul(P,comm);const T=sub(P,eye(2));periodic.push(Number(abs(T[0][0]*T[1][1]-T[0][1]*T[1][0])))}
  assert(periodic.join(",")==="1,5,16,45,121,320,841,2205","periodic point counts");
  report.cat={periodic};
  // Quartic recurrence: Jacobian is affine in g'; checking -1,0,1 is sufficient for the degree-two identity.
  const Om=[[0n,0n,1n,0n],[0n,0n,-4n,1n],[-1n,4n,0n,0n],[0n,-1n,0n,0n]];
  assert(rank(Om)===4,"nondegenerate form");
  for(const d of [-1n,0n,1n]){
    const J=[[0n,1n,0n,0n],[0n,0n,1n,0n],[0n,0n,0n,1n],[-1n,4n,-6n+d,4n]];
    assert(eq(mul(mul(trans(J),Om),J),Om),"fourth-difference symplectic identity");
  }
  report.fourthDifference={formRank:4,polynomialIdentitySamples:3};
  // Hankel rank via exact integer row scaling.
  const hk=[k=>[1n,4n*2n**BigInt(k)],k=>[3n+3n**BigInt(k),16n*4n**BigInt(k)],k=>[1n,2n*BigInt(k+1)*BigInt(k+2)]];
  const ranks=hk.map(f=>Array.from({length:8},(_,m)=>rationalRank(Array.from({length:m+1},(_,i)=>Array.from({length:m+1},(_,j)=>f(i+j))))));
  assert(ranks[0].every(x=>x===1)&&ranks[1].every((x,i)=>x===Math.min(i+1,2))&&ranks[2].every((x,i)=>x===i+1),"Hankel ranks");
  report.hankel=ranks;
  // 4-point Gram eigenvalues, checked through explicit eigenvectors (multiply Gram by 2).
  const D2=[[0n,9n,25n,25n],[9n,0n,25n,25n],[25n,25n,0n,9n],[25n,25n,9n,0n]];
  const P4=eye(4).map((r,i)=>r.map(x=>4n*x-1n)); // 4P
  const GramScaled=scale(mul(mul(P4,D2),P4),-1n); // 32G
  const eig=[[0n,[1n,1n,1n,1n]],[144n,[1n,-1n,0n,0n]],[144n,[0n,0n,1n,-1n]],[656n,[1n,1n,-1n,-1n]]];
  for(const [l,v] of eig){const col=v.map(x=>[x]);assert(eq(mul(GramScaled,col),scale(col,l)),"four point Gram eigenpair")}
  report.fourPointGram={eigenvalues:["0","9/2","9/2","41/2"]};
  // Mixed density cross ratios: row/column rescalings cancel.
  let crossChecks=0;
  for(let i=0;i<3;i++)for(let j=0;j<3;j++){
    const w=(i,j)=>2n**BigInt(i*j);
    const s=(i,j)=>BigInt(i+2)*BigInt(j+3)*w(i,j);
    assert(w(i,j)*w(i+1,j+1)===2n*w(i+1,j)*w(i,j+1),"mixed cross ratio");
    assert(s(i,j)*s(i+1,j+1)===2n*s(i+1,j)*s(i,j+1),"rescaling");
    crossChecks++;
  }
  report.densityCrossRatios={checkedCells:crossChecks,ratio:"2"};
  // Null direction tomography: integer multiples (5,3,4) of the normalized lightlike vectors.
  function symRow(v){
    const r=[];for(let i=0;i<v.length;i++)for(let j=i;j<v.length;j++)r.push((i===j?1n:2n)*v[i]*v[j]);return r;
  }
  const tomography=[];
  for(let d=3;d<=10;d++){
    const rows=[];
    for(let i=1;i<d;i++)for(const sign of [-1n,1n]){
      const v=Array(d).fill(0n);v[0]=1n;v[i]=sign;rows.push(symRow(v));
    }
    for(let i=1;i<d;i++)for(let j=i+1;j<d;j++){
      const v=Array(d).fill(0n);v[0]=5n;v[i]=3n;v[j]=4n;rows.push(symRow(v));
    }
    const n=d*(d+1)/2-1;assert(rank(rows)===n,"null tomography rank");
    const t=Array(d).fill(0n);t[0]=1n;
    assert(rank([...rows,symRow(t)])===n+1,"timelike measurement");
    tomography.push({dimension:d,nullRank:n,fullRank:n+1});
  }
  report.tomography=tomography;
  // Invariant quadratic forms under plane energy-exchange rotations.
  function symBasis(n){
    const bs=[];for(let i=0;i<n;i++)for(let j=i;j<n;j++){const S=zero(n,n);S[i][j]=1n;S[j][i]=1n;bs.push(S)}return bs;
  }
  const basis=symBasis(4);
  const edgeSets=[[],[[0,1]],[[0,1],[2,3]],[[0,1],[1,2],[2,3]]];
  const invariantDims=edgeSets.map(edges=>{
    const rows=[];
    for(const [i,j] of edges){
      const R=scale(eye(4),5n);R[i][i]=3n;R[j][j]=3n;R[i][j]=-4n;R[j][i]=4n;
      const cols=basis.map(S=>sub(mul(mul(trans(R),S),R),scale(S,25n)).flat());
      rows.push(...trans(cols));
    }
    return 10-rank(rows);
  });
  assert(invariantDims.join(",")==="10,4,2,1","quadratic response invariant dimensions");
  report.invariantQuadraticForms=invariantDims;
  // Rank-one focus kicks, 3 rational directions, 4 events = 81 cases.
  const dirs=[[5n,0n],[0n,5n],[3n,4n]];
  let focusCases=0;
  for(let c=0;c<81;c++){
    let t=c;const K=zero(2,2); // numerator of K over 25
    for(let e=0;e<4;e++){const v=dirs[t%3];t=Math.floor(t/3);for(let i=0;i<2;i++)for(let j=0;j<2;j++)K[i][j]+=v[i]*v[j]}
    const tr=K[0][0]+K[1][1],det=K[0][0]*K[1][1]-K[0][1]*K[1][0];
    assert(tr===100n,"trace");
    const f1=tr*25n*64n-4n*det,f2=tr*25n*64n-det;
    assert(4n*f2-f1===3n*tr*25n*64n,"two-scale recovery");
    focusCases++;
  }
  report.focusing={cases:focusCases,trace:4};
  // Shell recurrence and exact static optical interval integral (floating point).
  function shells(C,N,mu=1){
    const s=Math.sqrt(1-C),a=2*s*mu/C,b=mu*mu/C;
    let R=0,L=1,D=0,properLower=0,maxResidual=0,maxPressureRatio=0;
    const rows=[];
    for(let n=1;n<=N;n++){
      const prev=R,M=C*prev/2;
      const A=prev+a;
      R=(A+Math.hypot(A,2*Math.sqrt(b)))/2;
      const fminus=Math.sqrt(1-2*M/R);
      maxResidual=Math.max(maxResidual,Math.abs(fminus-s-mu/R));
      const interval=R-prev+(prev===0?0:2*M*Math.log1p((R-prev)/(prev-2*M)));
      D+=L*interval;
      L*=s/(s+mu/R);
      properLower+=R-prev;
      const p=(1/(s*(s+mu/R))-1)/4;
      maxPressureRatio=Math.max(maxPressureRatio,p);
      if([1,10,100,1000,10000,100000].includes(n))rows.push({n,R,M:C*R/2,L,D,pressureRatio:p});
    }
    assert(maxResidual<1e-12,"shell junction residual");
    assert(Math.abs(properLower-R)<1e-7,"proper-distance lower bound");
    if(C<=.8)assert(maxPressureRatio<=1+1e-12,"dominant energy inequality");
    return {C,alpha:C/(2*(1-C)),maxResidual,maxPressureRatio,rows};
  }
  const shellReport=[.25,.5,2/3,.75,.8].map(C=>shells(C,100000));
  const d=shellReport[3].rows.at(-1).D;
  assert(Math.abs(d-19.7130060047)<1e-8,"C=3/4 regression");
  report.shells=shellReport;
  return report;
}
console.log(JSON.stringify(audit(), null, 2));
