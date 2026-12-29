function key(a,b){return a<b?`${a},${b}`:`${b},${a}`}

function endpoints(x){return x>0?[2*x-1,2*x]:[-2*x,-2*x-1]}

function adj(p){let last=0,out=[];for(const x of p){let [a,b]=endpoints(x);out.push([last,a]);last=b}out.push([last,2*p.length+1]);return out}

function setAdj(p){return new Set(adj(p).map(([a,b])=>key(a,b)))}

function dist(A,B){let z=0;for(const e of A)if(!B.has(e))z++;return z}

function decode(n,E){const a=new Map();for(const [u,v] of E){if(u===v||a.has(u)||a.has(v))return null;a.set(u,v);a.set(v,u)}if(a.size!==2*n+2)return null;const seen=new Set(),p=[];let u=0;while(true){const v=a.get(u);if(v===2*n+1)return p.length===n?p:null;if(v===undefined||v===0)return null;const g=Math.ceil(v/2);if(seen.has(g))return null;seen.add(g);p.push(v%2?g:-g);u=v%2?v+1:v-1;}}

function* choose(xs,j,i=0,acc=[]){if(j===0){yield acc.slice();return}for(let z=i;z<=xs.length-j;z++){acc.push(xs[z]);yield* choose(xs,j-1,z+1,acc);acc.pop()}}

function* match(xs){if(!xs.length){yield [];return}for(let j=1;j<xs.length;j++){for(const m of match(xs.slice(1,j).concat(xs.slice(j+1))))yield [[xs[0],xs[j]],...m]}}

function center(inputs,k){
 if(!inputs.length)throw Error("nonempty input required");
 const n=inputs[0].length,ref=adj(inputs[0]),A=setAdj(inputs[0]),all=inputs.map(setAdj),at=new Map();
 ref.forEach(([a,b],i)=>{at.set(a,i);at.set(b,i)});
 const rk=ref.map(([a,b])=>key(a,b));
 const data=all.map(I=>{let B=rk.filter(e=>!I.has(e)),D=[...I].filter(e=>!A.has(e));return {b:B.length,support:[...B.map(e=>"r:"+e),...D.map(e=>"p:"+e)]}});
 if(data.some(d=>d.b>2*k))return null;
 function terminal(R,P,t){
  const marked=new Set();for(const e of R)marked.add(rk.indexOf(e));
  const used=new Set();
  for(const e of P){const [u,v]=e.split(",").map(Number);if(used.has(u)||used.has(v))return null;used.add(u);used.add(v);marked.add(at.get(u));marked.add(at.get(v))}
  if(marked.size>t)return null;
  const extras=[];let run=0;for(let i=0;i<ref.length;i++){if(marked.has(i)){run=0;continue}if(run<t)extras.push(i);run++}
  for(let h=0;h<=t-marked.size;h++)for(const extra of choose(extras,h)){
   const cut=new Set([...marked,...extra]),ports=[...cut].flatMap(i=>ref[i]),rest=ref.filter((_,i)=>!cut.has(i));
   for(const m of match(ports)){
    const keys=new Set(m.map(([u,v])=>key(u,v)));
    if([...keys].some(e=>A.has(e))||[...P].some(e=>!keys.has(e)))continue;
    const p=decode(n,rest.concat(m));if(p!==null)return p;
   }
  }
  return null;
 }
 for(let t=0;t<=Math.min(k,n+1);t++){
  function search(S,R,P){
   const c=data.find(d=>d.b+t>k+d.support.filter(e=>S.has(e)).length);
   if(c===undefined)return terminal(R,P,t);
   for(const z of c.support){if(S.has(z))continue;const E=z[0]==="r"?R:P;if(E.size===t)continue;const e=z.slice(2);S.add(z);E.add(e);const p=search(S,R,P);S.delete(z);E.delete(e);if(p!==null)return p;}
   return null;
  }
  const p=search(new Set(),new Set(),new Set());if(p!==null){const C=setAdj(p);if(!all.every(I=>dist(I,C)<=k))throw Error("invalid witness");return p}
 }
 return null;
}

function* perms(xs){if(!xs.length){yield [];return}for(let i=0;i<xs.length;i++)for(const p of perms(xs.slice(0,i).concat(xs.slice(i+1)))){yield [xs[i],...p];yield [-xs[i],...p]}}

function verify(){let count=0;let seed=1729;function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
function check(P,k,all){const Is=P.map(setAdj);const expected=all.some(C=>Is.every(I=>dist(I,C)<=k));const found=center(P,k);if((found!==null)!==expected)throw Error(JSON.stringify({P,k,found,expected}));count++}
const p2=[...perms([1,2])],a2=p2.map(setAdj);
for(let m=1;m<(1<<p2.length);m++){const P=p2.filter((_,i)=>m&(1<<i));for(let k=0;k<=3;k++)check(P,k,a2)}
for(const n of [3,4]){const ps=[...perms(Array.from({length:n},(_,i)=>i+1))],a=ps.map(setAdj);for(let j=0;j<100;j++){const P=Array.from({length:1+rnd(6)},()=>ps[rnd(ps.length)]);for(let k=0;k<=n+1;k++)check(P,k,a)}}
return count}

console.log('Brute-force comparison cases: '+verify());
