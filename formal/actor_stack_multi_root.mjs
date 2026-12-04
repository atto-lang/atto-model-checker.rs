// Independent bounded model of static actor entry admission with cached DAG suffixes.
// Does not execute Rust, emitted Wasm, or actual native frames.
function verifyStaticRoots(graph, entries, limit) {
  const state = Array(graph.length).fill(0), depth = Array(graph.length).fill(0);
  let completed=0;
  function root(start) {
    if (!Number.isInteger(start) || start<0 || start>=graph.length) throw new Error("invalid index");
    if (state[start]===2) return depth[start];
    const stack=[[start,0]]; state[start]=1;
    while(stack.length) {
      const top=stack.at(-1), f=top[0], next=top[1];
      if(next===graph[f].length){
        depth[f]=1+Math.max(0,...graph[f].map(i=>depth[i]));
        state[f]=2; completed++; stack.pop(); continue;
      }
      const c=graph[f][top[1]++];
      if (!Number.isInteger(c)||c<0||c>=graph.length) throw new Error("invalid index");
      if(state[c]===1) throw new Error("recursion");
      if(state[c]===0){
        if(stack.length>=limit) throw new Error("depth");
        state[c]=1; stack.push([c,0]);
      }
    }
    if(depth[start]>limit)throw new Error("depth");
    return depth[start];
  }
  try{
    for(const [node,initializer] of entries) {
      if(root(node)+(initializer?1:0)>limit)throw new Error("depth");
    }
    return {accepted:true,completed};
  }catch(e){return {accepted:false,reason:e.message,completed};}
}
function pathOracle(graph, entries, limit){
  function visit(f,path,remaining){
    if(!Number.isInteger(f)||f<0||f>=graph.length||remaining===0||path.has(f))return false;
    const next=new Set(path);next.add(f);
    return graph[f].every(c=>visit(c,next,remaining-1));
  }
  return entries.every(([node,initializer])=>visit(node,new Set(),limit-(initializer?1:0)));
}
function selfTest(){
  let cases=0,accepted=0,denied=0;
  for(let mask=0;mask<512;mask++){
    const graph=Array.from({length:3},(_,i)=>Array.from({length:3},(_,j)=>j).filter(j=>(mask&(1<<(i*3+j)))!==0));
    for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let mode=0;mode<4;mode++)for(let limit=1;limit<=3;limit++){
      const entries=[[a,!!(mode&1)],[b,!!(mode&2)]];
      const actual=verifyStaticRoots(graph,entries,limit);
      const expected=pathOracle(graph,entries,limit);
      if(actual.accepted!==expected || actual.completed>graph.length)throw Error(JSON.stringify({graph,entries,limit,actual,expected}));
      cases++;if(expected)accepted++;else denied++;
    }
  }
  const invalid=verifyStaticRoots([[1]],[[0,true]],64);
  if(invalid.accepted||invalid.reason!=="invalid index")throw Error("synthetic alias");
  const repeated=verifyStaticRoots([[1],[]],Array.from({length:1025},()=>[0,false]),64);
  if(!repeated.accepted||repeated.completed!==2)throw Error("memo reuse");
  return {cases,accepted,denied,invalid,repeated};
}
console.log(JSON.stringify(selfTest(),null,2));
