// Bounded abstract lifecycle witness for the typed pooled actor ABI.
// Two reusable slots, two tenants (fixed slot owner), two incarnations each.
// Serialized host actions. Drop is an observation, not a verified allocator.
function explore(mutant="correct"){
 const blank=()=>({phase:0,gen:0,init:0,teardown:0,charge:0,backing:0,published:0});
 const initial=[blank(),blank()];
 const key=JSON.stringify;
 const queue=[{s:initial,path:[]}],seen=new Set([key(initial)]);
 const actions=[];
 for(let slot=0;slot<2;slot++){
  for(const kind of ["reserve","allocate","init_ok","init_trap","publish","message","message_trap","close","teardown_ok","teardown_trap","force","drop","refund"])
   for(let owner=0;owner<2;owner++)for(let gen=1;gen<=2;gen++)actions.push({slot,kind,owner,gen});
 }
 function transition(s,a){
  const t=s[a.slot],n={...t};
  if(a.owner!==a.slot&&mutant!=="foreign")return null;
  if(a.kind!=="reserve"&&a.gen!==t.gen&&mutant!=="stale")return null;
  switch(a.kind){
   case "reserve":
    if(t.phase!==0||t.gen===2||a.gen!==t.gen+1)return null;
    Object.assign(n,{phase:1,gen:a.gen,charge:1,backing:0,init:0,teardown:0,published:0});break;
   case "allocate":if(t.phase!==1)return null;n.phase=2;n.backing=1;break;
   case "init_ok":if(t.phase!==2)return null;n.phase=3;n.init++;break;
   case "init_trap":if(t.phase!==2)return null;n.phase=5;n.init++;break;
   case "publish":
    if(t.phase!==3&&!(mutant==="publish_early"&&t.phase===2))return null;
    n.phase=4;n.published=1;break;
   case "message":if(t.phase!==4)return null;break;
   case "message_trap":if(t.phase!==4)return null;n.phase=5;n.published=0;break;
   case "close":if(t.phase!==4)return null;n.phase=6;n.published=0;break;
   case "teardown_ok":case "teardown_trap":
    if(t.phase!==6&&!(mutant==="repeat_teardown"&&t.phase===5&&t.teardown))return null;
    n.teardown++;n.phase=5;break;
   case "force":if(![1,2,3,4].includes(t.phase))return null;n.phase=5;n.published=0;break;
   case "drop":if(t.phase!==5)return null;n.phase=7;n.backing=0;break;
   case "refund":if(t.phase!==7&&!(mutant==="early_refund"&&t.phase===5))return null;
    n.phase=0;n.charge=0;break;
   default:throw Error("unknown action");
  }
  const out=s.slice();out[a.slot]=n;return out;
 }
 function invariant(t){
  return t.charge===(t.phase!==0?1:0)&&t.backing<=t.charge
    &&t.init<=1&&t.teardown<=1&&t.teardown<=t.init
    &&t.published===(t.phase===4?1:0)
    &&(!t.published||(t.init===1&&t.backing===1))
    &&(t.phase!==7||t.backing===0);
 }
 let edges=0,denials=0,drains=0,terminals=0;
 for(let i=0;i<queue.length;i++){
  const {s,path}=queue[i];let enabled=0;
  for(const a of actions){
   const n=transition(s,a);
   if(!n){denials++;continue;}
   edges++;enabled++;
   let error=null;
   if(a.owner!==a.slot)error="foreign authority";
   if(a.kind!=="reserve"&&a.gen!==s[a.slot].gen)error="stale generation";
   if(!n.every(invariant))error="lifecycle invariant";
   if(a.kind==="refund"&&s[a.slot].backing)error="refund before drop";
   if(a.kind==="publish"&&s[a.slot].init!==1)error="premature publication";
   if(a.kind.startsWith("teardown_")&&s[a.slot].teardown)error="repeat teardown";
   if(key(n[1-a.slot])!==key(s[1-a.slot]))error="peer changed";
   if(error)return {status:"counterexample",error,path:[...path,a]};
   const k=key(n);if(!seen.has(k)){seen.add(k);queue.push({s:n,path:[...path,a]});}
  }
  if(!enabled){terminals++;if(s.some(t=>t.phase!==0||t.gen!==2))throw Error("unexpected terminal");}
  let d=s;
  for(let slot=0;slot<2;slot++){
   const apply=kind=>{const next=transition(d,{slot,kind,owner:slot,gen:d[slot].gen});if(!next)throw Error("drain failure");d=next;};
   if([1,2,3,4].includes(d[slot].phase))apply("force");
   if(d[slot].phase===6)apply("teardown_trap");
   if(d[slot].phase===5)apply("drop");
   if(d[slot].phase===7)apply("refund");
  }
  if(d.some(t=>t.phase||t.charge||t.backing||t.published))throw Error("incomplete drain");
  drains++;
  if(queue.length>10000)throw Error("state budget");
 }
 return {status:"PASS_BOUNDED_MODEL",states:queue.length,edges,denials,drains,terminals};
}
const correct=explore();
if(correct.status!=="PASS_BOUNDED_MODEL")throw Error(JSON.stringify(correct));
const mutants={};
for(const m of ["foreign","stale","publish_early","repeat_teardown","early_refund"]){
 const v=explore(m);if(v.status!=="counterexample")throw Error("surviving mutant "+m);mutants[m]=v;
}
console.log(JSON.stringify({correct,mutants}));
