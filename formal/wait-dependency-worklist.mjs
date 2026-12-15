// Independent finite model differential; not native Rust execution.
function verify(){
 const assert=(p,m)=>{if(!p)throw Error(m)};
 function worklist(graph,seeds,mutant){
   const n=graph.length,reverse=Array.from({length:n},()=>[]),left=[],owners=[],queue=[];
   let done=0;
   function mark(i){if(!(done&(1<<i))){done|=1<<i;queue.push(i)}}
   for(let i=0;i<n;i++)if(seeds&(1<<i))mark(i);
   for(let i=0;i<n;i++)for(const mask of graph[i]){
     const deps=Array.from({length:n},(_,j)=>j).filter(j=>mask&(1<<j));
     const id=left.length;owners.push(i);left.push(deps.length);
     for(const j of deps)reverse[j].push(id);
     if(!deps.length)mark(i);
   }
   for(let k=0;k<queue.length;k++)for(const a of reverse[queue[k]]){
     assert(left[a]>0,"counter underflow");
     if(--left[a]===0||mutant==="anyPrerequisite")mark(owners[a]);
   }
   return done;
 }
 function oracle(graph,seeds){
   let done=seeds;
   while(true){
     let next=done;
     for(let i=0;i<graph.length;i++)if(graph[i].some(mask=>(mask&done)===mask))next|=1<<i;
     if(next===done)return done;
     done=next;
   }
 }
 const options=[[]];
 for(let a=0;a<8;a++){options.push([a]);for(let b=a+1;b<8;b++)options.push([a,b]);}
 let graphs=0,checks=0,conditional=0,unresolved=0,allPossible=0;
 const mutants={anyPrerequisite:0,externalAsKnown:0,externalAsImpossible:0};
 for(const a of options)for(const b of options)for(const c of options){
   for(let external=0;external<8;external++){
     const graph=[a,b,c].map((xs,i)=>external&(1<<i)?[]:xs);
     const known=worklist(graph,0),optimistic=worklist(graph,external);
     assert(known===oracle(graph,0)&&optimistic===oracle(graph,external),"differential");
     assert((known&optimistic)===known,"nonmonotone seeds");
     if(known===7)allPossible++;
     else if(optimistic===7)conditional++;
     else unresolved++;
     if(worklist(graph,external,"anyPrerequisite")!==optimistic)mutants.anyPrerequisite++;
     if(known!==optimistic){mutants.externalAsKnown++;mutants.externalAsImpossible++;}
     graphs++;checks+=3;
   }
 }
 for(const x of Object.values(mutants))assert(x>0,"mutation survived");
 assert(graphs===405224,"coverage");
 return {scope:"ABSTRACT_WORKLIST_DIFFERENTIAL_ONLY",graphs,checks,allPossible,conditional,unresolved,mutants};
}
console.log(JSON.stringify(verify()));
