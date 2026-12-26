// Unsigned (unordered adjacency) extension; Node.js, no dependencies.
function edge(a,b){return a<b?`${a}:${b}`:`${b}:${a}`}

function difference(a,b){return new Set([...a].filter(x=>!b.has(x)))}

function subset(a,b){return [...a].every(x=>b.has(x))}

function identity(n){return Array.from({length:n},(_,i)=>i+1)}

function adjacency(p){return new Set(p.slice(1).map((g,i)=>edge(p[i],g)))}

function* combinations(xs,k,start=0,prefix=[]){if(k===0){yield prefix;return;}for(let i=start;i<=xs.length-k;i++)yield* combinations(xs,k-1,i+1,[...prefix,xs[i]])}

function* orders(xs){if(!xs.length){yield [];return;}for(let i=0;i<xs.length;i++)for(const p of orders(xs.filter((_,j)=>i!==j)))yield [xs[i],...p]}

function* orientations(bs,i=0,p=[]){if(i===bs.length){yield p;return;}yield* orientations(bs,i+1,p.concat(bs[i]));if(bs[i].length>1)yield* orientations(bs,i+1,p.concat([...bs[i]].reverse()))}

function complete(n,d,D,A){
 const R=adjacency(identity(n)),mandatory=new Set([...D].map(e=>Number(e.split(":")[0]))),special=new Set([0,n,...mandatory]);
 for(const e of A)for(const x of e.split(":").map(Number)){special.add(x-1);special.add(x);}
 if(mandatory.size>d)return null;
 const marks=[...special].sort((a,b)=>a-b),U=new Set(marks);
 for(let i=1;i<marks.length;i++){
   const a=marks[i-1],b=marks[i];
   for(let j=1;j<=2*d&&a+j<b;j++){U.add(a+j);U.add(b-j);}
 }
 const optional=[...U].filter(j=>0<j&&j<n&&!mandatory.has(j)).sort((a,b)=>a-b);
 for(let t=mandatory.size;t<=Math.min(d,n-1);t++)for(const extra of combinations(optional,t-mandatory.size)){
   const cuts=[...mandatory,...extra].sort((a,b)=>a-b),want=new Set(cuts.map(j=>edge(j,j+1)));
   const bs=[];let start=0;for(const j of [...cuts,n]){bs.push(identity(n).slice(start,j));start=j;}
   for(const order of orders(bs))for(const p of orientations(order)){
     const C=adjacency(p),X=difference(R,C);
     if(X.size===t&&subset(want,X)&&subset(A,C))return p;
   }
 }
 return null;
}

function center(genomes,d){
 if(!genomes.length)throw Error("nonempty input required");
 if(!Number.isInteger(d)||d<0)throw Error("nonnegative integer radius required");
 const ref=genomes[0],n=ref.length;if(n===0)return [];
 const rank=new Map(ref.map((g,i)=>[g,i+1]));
 const inputs=genomes.map(p=>{if(p.length!==n||new Set(p).size!==n||p.some(g=>!rank.has(g)))throw Error("invalid permutation");return adjacency(p.map(g=>rank.get(g)));});
 const R=inputs[0],diffs=inputs.map(I=>[difference(R,I),difference(I,R)]);
 if(diffs.some(([F])=>F.size>2*d))return null;
 const seen=new Set();
 function visit(D,A){
   if(D.size>d||A.size>d)return null;
   const key=JSON.stringify([[...D].sort(),[...A].sort()]);if(seen.has(key))return null;seen.add(key);
   const p=complete(n,d,D,A);if(p===null)return null;
   const C=adjacency(p),X=difference(R,C),Y=difference(C,R),i=inputs.findIndex(I=>difference(I,C).size>d);
   if(i<0)return p;
   const [F,B]=diffs[i];
   for(const e of difference(F,X)){const q=visit(new Set([...D,e]),A);if(q!==null)return q;}
   for(const e of difference(B,Y)){const q=visit(D,new Set([...A,e]));if(q!==null)return q;}
   return null;
 }
 const p=visit(new Set(),new Set());return p===null?null:p.map(g=>ref[g-1]);
}

function test(){
 let count=0,completionCases=0,seed=17;function rng(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;}
 function check(inputs,d,all){
   const I=inputs.map(adjacency),expected=all.some(C=>I.every(x=>difference(x,C).size<=d)),p=center(inputs,d);
   if((p!==null)!==expected||p!==null&&!I.every(x=>difference(x,adjacency(p)).size<=d))throw Error(JSON.stringify({inputs,d,p,expected}));count++;
 }
 const g4=[...orders(identity(4))],a4=g4.map(adjacency);
 for(const a of g4)for(const b of g4)for(let d=0;d<=3;d++)check([identity(4),a,b],d,a4);
 for(const n of [5,6]){
   const gs=[...orders(identity(n))],all=gs.map(adjacency),R=adjacency(identity(n));
   for(let j=0;j<80;j++){
     check(Array.from({length:2+rng()%5},()=>gs[rng()%gs.length]),rng()%n,all);
     const C=all[rng()%all.length],D=new Set([...difference(R,C)].filter(()=>rng()%2===0)),A=new Set([...difference(C,R)].filter(()=>rng()%2===0)),d=rng()%n;
     const feasible=all.filter(T=>difference(R,T).size<=d&&subset(D,difference(R,T))&&subset(A,T));
     const p=complete(n,d,D,A),best=feasible.reduce((m,T)=>Math.min(m,difference(R,T).size),Infinity);
     if((p===null)!==(!feasible.length)||p!==null&&(difference(R,adjacency(p)).size!==best||!subset(D,difference(R,adjacency(p)))||!subset(A,adjacency(p))))throw Error("unsigned completion failure");
     completionCases++;
   }
 }
 // Long-gap cases: enumerate all cut subsets up to d directly, not all n! permutations.
 for(let j=0;j<60;j++){
   const n=22,d=2,R=adjacency(identity(n));const cuts=[...combinations(identity(n-1),2)];
   const all=[];for(let t=0;t<=d;t++)for(const c of combinations(identity(n-1),t)){
     const bs=[];let start=0;for(const k of [...c,n]){bs.push(identity(n).slice(start,k));start=k;}
     for(const o of orders(bs))for(const p of orientations(o))all.push(adjacency(p));
   }
   const T=all[rng()%all.length],D=new Set([...difference(R,T)].filter(()=>rng()%2===0)),A=new Set([...difference(T,R)].filter(()=>rng()%2===0));
   const expected=all.filter(C=>subset(D,difference(R,C))&&subset(A,C)).reduce((m,C)=>Math.min(m,difference(R,C).size),Infinity);
   const p=complete(n,d,D,A);
   if((p===null?Infinity:difference(R,adjacency(p)).size)!==expected)throw Error("long-gap failure");
   completionCases++;
 }
 return {centerCases:count,completionCases};
}

if (require.main === module) console.log(test());
module.exports={center,complete,adjacency,test};
