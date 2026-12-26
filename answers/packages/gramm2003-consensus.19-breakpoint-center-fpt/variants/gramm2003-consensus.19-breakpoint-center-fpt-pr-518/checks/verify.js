// Reference implementation; Node.js, no dependencies.
function difference(a,b){return new Set([...a].filter(x=>!b.has(x)))}

function intersectionSize(a,b){return [...a].filter(x=>b.has(x)).length}

function subset(a,b){return [...a].every(x=>b.has(x))}

function edge(a,b){return a<b?`${a}:${b}`:`${b}:${a}`}

function adjacency(p){
 const n=p.length, A=new Set();let last=0;
 for(const g of p){const l=2*Math.abs(g)-1,r=l+1;
   A.add(edge(last,g>0?l:r));last=g>0?r:l;}
 A.add(edge(last,2*n+1));return A;
}

function identity(n){return Array.from({length:n},(_,i)=>i+1)}

function* combinations(xs,k,start=0,prefix=[]){
 if(k===0){yield prefix;return;}
 for(let i=start;i<=xs.length-k;i++)yield* combinations(xs,k-1,i+1,[...prefix,xs[i]]);
}

function* orders(xs){
 if(xs.length===0){yield [];return;}
 for(let i=0;i<xs.length;i++)for(const tail of orders(xs.filter((_,j)=>i!==j)))yield [xs[i],...tail];
}

function* orientations(blocks,i=0,prefix=[]){
 if(i===blocks.length){yield prefix;return;}
 const b=blocks[i];yield* orientations(blocks,i+1,prefix.concat(b));
 yield* orientations(blocks,i+1,prefix.concat([...b].reverse().map(x=>-x)));
}

function* route(n,cuts){
 if(!cuts.length){yield identity(n);return;}
 const b=[];let p=0;
 for(const c of cuts){b.push(identity(n).slice(p,c));p=c;}
 b.push(identity(n).slice(p));
 for(const ord of orders(b.slice(1,-1)))
   for(const mid of orientations(ord))yield [...b[0],...mid,...b[b.length-1]];
}

function complete(n,d,D,A){
 const ref=adjacency(identity(n));const mandatory=new Set();
 for(const e of [...D,...A])for(const p of e.split(":").map(Number))mandatory.add(Math.floor(p/2));
 if(mandatory.size>d)return null;
 const special=new Set([...mandatory,0,n]);const representatives=new Set(special);
 let count=0;
 for(let j=0;j<=n;j++){if(special.has(j))count=0;
   else if(count<d){representatives.add(j);count++;}}
 const optional=[...representatives].filter(j=>!mandatory.has(j)).sort((a,b)=>a-b);
 for(let t=mandatory.size;t<=Math.min(d,n+1);t++){
   for(const extra of combinations(optional,t-mandatory.size)){
     const cuts=[...mandatory,...extra].sort((a,b)=>a-b);
     const wanted=new Set(cuts.map(j=>edge(2*j,2*j+1)));
     for(const p of route(n,cuts)){
       const C=adjacency(p), removed=difference(ref,C);
       if(removed.size!==t||!subset(wanted,removed)||!subset(A,C)||[...D].some(e=>C.has(e)))continue;
       return p;
     }
   }
 }
 return null;
}

function center(genomes,d){
 if(!genomes.length)throw Error("at least one input required");
 const n=genomes[0].length;
 if(!Number.isInteger(d)||d<0)throw Error("nonnegative integer radius required");
 const ref=genomes[0], ranks=new Map(ref.map((g,i)=>[Math.abs(g),[i+1,Math.sign(g)]]));
 const inputs=genomes.map(p=>{
   if(p.length!==n||new Set(p.map(Math.abs)).size!==n||p.some(g=>!ranks.has(Math.abs(g))))throw Error("invalid signed permutation");
   return adjacency(p.map(g=>ranks.get(Math.abs(g))[0]*Math.sign(g)*ranks.get(Math.abs(g))[1]));});
 const R=inputs[0], diffs=inputs.map(I=>[difference(R,I),difference(I,R)]);
 if(diffs.some(([F])=>F.size>2*d))return null;
 const seen=new Set();
 function visit(D,A){
   if(D.size>d||A.size>d)return null;
   const key=JSON.stringify([[...D].sort(),[...A].sort()]);
   if(seen.has(key))return null;seen.add(key);
   const p=complete(n,d,D,A);if(p===null)return null;
   const C=adjacency(p),X=difference(R,C),Y=difference(C,R);
   const i=inputs.findIndex(I=>difference(I,C).size>d);
   if(i<0)return p;
   const [F,B]=diffs[i];
   for(const e of difference(F,X)){const q=visit(new Set([...D,e]),A);if(q!==null)return q;}
   for(const e of difference(B,Y)){const q=visit(D,new Set([...A,e]));if(q!==null)return q;}
   return null;
 }
 const p=visit(new Set(),new Set());
 return p===null?null:p.map(g=>Math.sign(g)*ref[Math.abs(g)-1]);
}

function* allGenomes(n){
 for(const p of orders(identity(n)))for(const s of orientations(p.map(x=>[x])))yield s;
}

function test(){
 let count=0,completionCases=0,seed=123456789;
 function rng(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;}
 function check(n,inputs,d,all){
   const adj=inputs.map(adjacency);
   const expected=all.some(C=>adj.every(I=>difference(I,C).size<=d));
   const p=center(inputs,d);
   if((p!==null)!==expected||p!==null&&!adj.every(I=>difference(I,adjacency(p)).size<=d))throw Error(JSON.stringify({n,inputs,d,expected,p}));
   count++;
 }
 const g3=[...allGenomes(3)],a3=g3.map(adjacency);
 for(const a of g3)for(const b of g3)for(let d=0;d<=3;d++)check(3,[identity(3),a,b],d,a3);
 for(const n of [4,5]){
   const gs=[...allGenomes(n)],all=gs.map(adjacency),R=adjacency(identity(n));
   for(let j=0;j<70;j++){
     const inputs=Array.from({length:2+rng()%4},()=>gs[rng()%gs.length]);
     check(n,inputs,rng()%(n+2),all);
     const target=all[rng()%all.length], X=difference(R,target),Y=difference(target,R);
     const D=new Set([...X].filter(()=>rng()%2===0)),A=new Set([...Y].filter(()=>rng()%2===0));
     const d=rng()%(n+2);
     const feasible=all.filter(C=>difference(R,C).size<=d&&subset(D,difference(R,C))&&subset(A,C));
     const p=complete(n,d,D,A);
     const best=feasible.reduce((m,C)=>Math.min(m,difference(R,C).size),Infinity);
     if((p===null)!==(!feasible.length)||p!==null&&(!subset(D,difference(R,adjacency(p)))||!subset(A,adjacency(p))||difference(R,adjacency(p)).size!==best))throw Error("completion failure");
     completionCases++;
   }
 }
 return {centerCases:count,completionCases};
}

if (require.main === module) console.log(test());
module.exports={center,complete,adjacency,test};
