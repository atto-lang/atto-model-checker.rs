// Abstract cancellation/quiescence protocol. Does not exercise Java or prove scheduler refinement.
function explore(mode="correct"){
 const initial={settled:false,drained:false,physical:false,quotaHeld:true,timedHeld:true,mailQueued:false,mailRan:false,released:0};
 const states=[{s:initial,trace:[]}],seen=new Set([JSON.stringify(initial)]);let transitions=0,terminals=0;
 function add(s,action,changes){return [action,{...s,...changes}]}
 for(let i=0;i<states.length;i++){
  const {s,trace}=states[i],edges=[];
  if(!s.settled)edges.push(add(s,"cancel",{settled:true,...(mode==="cancel_releases"?{timedHeld:false,released:1}:{})}));
  if(s.settled&&!s.drained)edges.push(add(s,"drain",{drained:true}));
  if(!s.physical)edges.push(add(s,"physical_exit",{physical:true,quotaHeld:false}));
  if(!s.mailQueued)edges.push(add(s,"enqueue",{mailQueued:true}));
  if(s.mailQueued&&!s.mailRan&&(s.physical||mode==="overlap"))edges.push(add(s,"mailbox_turn",{mailRan:true}));
  if(s.timedHeld&&(s.physical&&s.drained||mode==="either_gate"&&(s.physical||s.drained)))edges.push(add(s,"retire_timed",{timedHeld:false,released:s.released+1}));
  if(!s.timedHeld&&mode==="double_release"&&s.released===1)edges.push(add(s,"retire_again",{released:2}));
  if(!edges.length){terminals++;if(s.timedHeld||s.quotaHeld||!s.mailRan||s.released!==1)throw Error("invalid terminal");}
  for(const [a,t] of edges){transitions++;let error=null;
   if(t.quotaHeld===t.physical)error="cohort retention";
   if(!t.timedHeld&&(!t.physical||!t.drained))error="premature timed release";
   if(t.mailRan&&!t.physical)error="overlapping mailbox";
   if(t.released>1)error="duplicate retirement";
   if(error)return {status:"COUNTEREXAMPLE",error,trace:[...trace,a],states:states.length,transitions};
   const key=JSON.stringify(t);if(!seen.has(key)){seen.add(key);states.push({s:t,trace:[...trace,a]});}
  }
 }
 return {status:"PASS_MODEL_ONLY",states:states.length,transitions,terminals};
}
const a=explore(),controls=Object.fromEntries(['cancel_releases','overlap','either_gate','double_release'].map(m=>[m,explore(m)]));if(a.status!=='PASS_MODEL_ONLY'||Object.values(controls).some(x=>x.status!=='COUNTEREXAMPLE'))throw Error('oracle failure');console.log(JSON.stringify({a,controls},null,2));
