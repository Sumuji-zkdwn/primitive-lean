// Standalone Node.js verifier. No dependencies. Run: node verify.js
function verify(){
  const assert=(b,msg)=>{if(!b)throw Error(msg)};
  const eye=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?1n:0n));
  const T=(n,i,j,a)=>{let x=eye(n);x[i][j]=a;return x};
  const mul=(a,b)=>a.map(row=>b[0].map((_,j)=>row.reduce((s,v,k)=>s+v*b[k][j],0n)));
  const tr=a=>a[0].map((_,i)=>a.map(row=>row[i]));
  const eq=(a,b)=>a.every((row,i)=>row.every((v,j)=>v===b[i][j]));
  const comm=(a,ai,b,bi)=>mul(mul(mul(a,b),ai),bi);
  let balanced=0, recycled=0, lattice=0, scalar=0;
  function build(n,i,j,h){
    if(j===i+1)return [T(n,i,j,h),T(n,i,j,-h)];
    const k=(i+j)/2,[a,ai]=build(n,i,k,h),[b,bi]=build(n,k,j,h);
    return [comm(a,ai,b,bi),comm(b,bi,a,ai)];
  }
  for(const m of [1,2,4,8,16])for(const h of [-3n,-1n,0n,2n,3n]){
    const [a,ai]=build(m+1,0,m,h);assert(eq(a,T(m+1,0,m,h**BigInt(m))),"balanced");
    assert(eq(mul(a,ai),eye(m+1)),"inverse");balanced++;
  }
  const P=[[0n,0n,1n],[1n,0n,0n],[0n,1n,0n]],Q=[[1n,0n,0n],[0n,0n,1n],[0n,-1n,0n]];
  const conj=(p,a)=>mul(mul(p,a),tr(p));
  const M=(a,b)=>conj(Q,comm(T(3,0,1,a),T(3,0,1,-a),conj(P,T(3,0,1,b)),conj(P,T(3,0,1,-b))));
  for(let a=-8n;a<=8n;a++)for(let b=-8n;b<=8n;b++){
    assert(eq(M(a,b),T(3,0,1,a*b)),"recycle product");
    assert(eq(mul(T(3,0,1,a),T(3,0,1,b)),T(3,0,1,a+b)),"sum");recycled++;
  }
  for(const h of [-3n,-1n,0n,2n,3n]){let a=h;for(let r=0;r<7;r++){assert(eq(M(a,a),T(3,0,1,h**(2n**BigInt(r+1)))),"square");a*=a;scalar++;}}
  // Exact shortest paths on finite cyclic quotients; coarse operations vanish.
  // Units s_(r+1); modulus s_r/s_(r+1). alpha=1/2; r>=1.
  // Finer moves have at least this unit cost. On the quotient unit steps suffice.
  for(let r=1;r<=5;r++){
    const N=2**(2**r); // use explicit BFS only for smaller moduli; analytic distance for huge ones
    if(N>65536)break;
    const ds=new Int32Array(N);ds.fill(-1);ds[0]=0;const queue=[0];
    for(let i=0;i<queue.length;i++){const u=queue[i];for(const v of [(u+1)%N,(u+N-1)%N])if(ds[v]<0){ds[v]=ds[u]+1;queue.push(v);}}
    assert(ds[N/2]===N/2,"midpoint quotient");
    for(let i=0;i<N;i++){assert(ds[i]===Math.min(i,N-i),"quotient distance");lattice++;}
  }
  // Quadratic observation moment: exact numerator at the curvature-cancellation boundary.
  // D^2=(tr(J)^2+2||J||_F^2)/24 for d=4. Use Pythagorean triples.
  for(const [s,c,k] of [[0n,1n,1n],[1n,0n,1n],[3n,4n,5n],[5n,12n,13n],[8n,15n,17n]]){
    const J=[[s*s,0n,s*c,0n],[0n,0n,0n,0n],[s*c,0n,-s*s,0n],[0n,0n,0n,-s*s]];
    const trace=J.reduce((z,row,i)=>z+row[i],0n),norm=J.flat().reduce((z,x)=>z+x*x,0n);
    assert(trace*trace+2n*norm===4n*s*s*k*k+3n*s**4n,"residual moment");scalar++;
  }
  // Simpson integration of phi'(u)^2, u phi'^2, u^2 phi'^2.
  const n=20000,lo=-40,hi=40,step=(hi-lo)/n,sum=[0,0,0];
  for(let i=0;i<=n;i++){const u=lo+i*step,e=Math.exp(-Math.abs(u)),p=u>=0?1/(1+e):e/(1+e),oneMinus=u>=0?e/(1+e):1/(1+e),w=p*p*oneMinus/(1+p),coef=i===0||i===n?1:i%2?4:2;for(let j=0;j<3;j++)sum[j]+=coef*w*u**j;}
  const [A,B,C]=sum.map(v=>v*step/3),Delta=C-B*B/A;
  assert(Math.abs(A-(1-Math.log(2)))<1e-10,"moment A");
  // finite product recurrence P_N(t/2)=t/(t+1) P_(N-1)(t)
  const prod=(t,n)=>Array.from({length:n},(_,j)=>t/(t+2**(-j-1))).reduce((p,x)=>p*x,1);
  for(const t of [.125,.25,.5,1,2])for(let n=1;n<=20;n++){const a=prod(t/2,n),b=t/(t+1)*prod(t,n-1);assert(Math.abs(a-b)<=1e-13*Math.max(a,b),"product recurrence");scalar++;}
  return {balanced_matrix_cases:balanced,recycled_integer_pairs:recycled,other_identity_cases:scalar,cyclic_quotient_vertices:lattice,profile_moments:{A,B,C,Delta},status:"PASS"};
}
console.log(JSON.stringify(verify(), null, 2));
