// Node.js >= 18; no dependencies. Input quartet array is in lexicographic
// order of sorted four-subsets, with resolutions 0=ab|cd, 1=ac|bd, 2=ad|bc.
export const combinations = (a,k) => k===0 ? [[]] :
  a.flatMap((x,i) => combinations(a.slice(i+1),k-1).map(y=>[x,...y]));
function* choose(a,k,start=0,prefix=[]) {
  if(k===0){yield prefix;return;}
  for(let i=start;i<=a.length-k;i++)yield* choose(a,k-1,i+1,[...prefix,a[i]]);
}
const range=n=>Array.from({length:n},(_,i)=>i);
const key=a=>a.join(",");
function resolution(s,p) {
  const other=s.filter(x=>!p.includes(x));
  return p.includes(s[0]) ? s.indexOf(p.find(x=>x!==s[0]))-1 :
    s.indexOf(other.find(x=>x!==s[0]))-1;
}
export function quintetWords() {
  const words=[];
  for(const single of range(5)){
    const four=range(5).filter(x=>x!==single);
    for(let i=1;i<=3;i++){
      const a=[four[0],four[i]], b=four.filter(x=>!a.includes(x));
      words.push(range(5).map(j=>{
        const s=range(5).filter(x=>x!==j);
        return resolution(s,a.every(x=>s.includes(x))?a:b);
      }));
    }
  }
  return words;
}
const words=quintetWords(), good=new Set(words.map(key));
const completion=range(5).map(i=>{
  const m=new Map();
  for(const w of words){
    const k=key(w.filter((_,j)=>j!==i));
    if(m.has(k)&&m.get(k)!==w[i])throw Error("ambiguous completion");
    m.set(k,w[i]);
  }
  return m;
});
export function kernel(n,Q,k) {
  if(!Number.isSafeInteger(n)||n<4||!Number.isSafeInteger(k)||k<0)
    throw Error("expected n>=4 and nonnegative integer k");
  const quartets=combinations(range(n),4);
  if(Q.length!==quartets.length||Q.some(a=>![0,1,2].includes(a)))
    throw Error("invalid complete quartet array");
  const idx=new Map(quartets.map((q,i)=>[key(q),i]));
  const ids=s=>range(5).map(j=>idx.get(key(s.filter((_,i)=>i!==j))));
  const votes=quartets.map(()=>[0,0,0]);
  for(const s of choose(range(n),5)){
    const is=ids(s), w=is.map(i=>Q[i]);
    for(let j=0;j<5;j++){
      const a=completion[j].get(key(w.filter((_,i)=>i!==j)));
      if(a!==undefined) votes[is[j]][a]++;
    }
  }
  const domains=votes.map((v,i)=>range(3).filter(a=>n-4+Number(a!==Q[i])<=v[a]+k));
  if(domains.some(d=>d.length===0)||domains.filter((d,i)=>!d.includes(Q[i])).length>k)
    return {status:"NO",domains,votes};
  if(n===4)return {status:"YES",assignment:Q.slice(),domains,votes};
  if(domains.every(d=>d.length===1)){
    const assignment=domains.map(d=>d[0]), distance=assignment.filter((a,i)=>a!==Q[i]).length;
    let valid=distance<=k;
    if(valid)for(const s of choose(range(n),5)) {
      if(!good.has(key(ids(s).map(i=>assignment[i])))){valid=false;break;}
    }
    return valid?{status:"YES",assignment,distance,domains,votes}:{status:"NO",domains,votes};
  }
  if(n>=2*k+4)return {status:"NO",domains,votes};
  return {status:"KERNEL",n,k,assignment:Q.slice(),domains,votes};
}
export function trees(n){
  let ts=[[[0,n],[1,n],[2,n]]];
  for(let leaf=3;leaf<n;leaf++){
    const v=n+leaf-2;
    ts=ts.flatMap(es=>es.map(([a,b],i)=>[...es.filter((_,j)=>i!==j),[a,v],[b,v],[leaf,v]]));
  }
  return ts;
}
export function assignment(n,es){
  const adj=range(2*n-2).map(()=>[]);
  for(const [u,v] of es){adj[u].push(v);adj[v].push(u);}
  const ds=range(n).map(i=>{
    const d=adj.map(()=>-1); d[i]=0;
    const q=[i]; for(const u of q)for(const v of adj[u])if(d[v]===-1){d[v]=d[u]+1;q.push(v);}
    return d;
  });
  return combinations(range(n),4).map(([a,b,c,d])=>{
    const w=[ds[a][b]+ds[c][d],ds[a][c]+ds[b][d],ds[a][d]+ds[b][c]];
    return w.indexOf(Math.min(...w));
  });
}
export function selfTest(){
  let min=5;
  for(let i=0;i<words.length;i++)for(let j=i+1;j<words.length;j++)
    min=Math.min(min,words[i].filter((x,k)=>x!==words[j][k]).length);
  if(words.length!==15||good.size!==15||min!==2)throw Error("wrong quintet table");
  let cases=0;
  const all=trees(6);
  if(all.length!==105)throw Error("wrong tree count");
  for(const t of all){
    const q=assignment(6,t);
    for(let p=-1;p<q.length;p++)for(const a of p<0?[0]:[0,1,2].filter(a=>a!==q[p])){
      const input=q.slice(); if(p>=0)input[p]=a;
      const got=kernel(6,input,1);
      if(got.status!=="YES"||key(got.assignment)!==key(q))throw Error("decoding failure");
      cases++;
    }
  }
  // All 243 inputs on five taxa, budgets 0..2, including abstentions.
  const lexWords=words.map(w=>w.slice().reverse()); // omit-index to lexicographic quartet order
  let small=0;
  for(let m=0;m<243;m++){
    let v=m;const q=range(5).map(()=>{let r=v%3;v=Math.floor(v/3);return r;});
    for(let k=0;k<=2;k++){
      const feasible=lexWords.some(w=>w.filter((a,i)=>a!==q[i]).length<=k);
      const got=kernel(5,q,k);
      if((got.status==="NO"&&feasible)||(got.status==="YES"&&!feasible))throw Error("unsafe decision");
      for(const w of lexWords.filter(w=>w.filter((a,i)=>a!==q[i]).length<=k))
        if(w.some((a,i)=>!got.domains[i].includes(a)))throw Error("unsafe domain");
      small++;
    }
  }
  return {quintetWords:words.length,minimumDistance:min,trees:all.length,oneErrorCases:cases,smallCases:small};
}
