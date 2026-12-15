// Bounded receipt identity + migration + physical retirement model.
// Two actor incarnations, two pin slots, at most three mint events per
// incarnation, two carriers, at most two migrations. Atomic transitions.
// No claim about actual scheduler, allocator, memory ordering, or fairness.
function explore(mutant="correct"){
 const initial={g:1,phase:0,carrier:1,epoch:0,parking:false,issued:0,slots:[0,0],held:0,backing:1,charge:1};
 const key=s=>JSON.stringify(s);
 const queue=[{s:initial,path:[]}],seen=new Set([key(initial)]);
 let edges=0,denied=0,terminals=0,restarts=0,releases=0,drainChecks=0;
 // phase: 0 live, 1 cancelling, 2 physically dropped, 3 refunded.
 const pins=s=>s.slots.filter(Boolean).length;
 function invariant(s){
  return s.held===pins(s)&&s.held>=0&&s.held<=2&&s.backing<=s.charge
    &&(s.held===0||s.backing===1)
    &&(s.phase<2||(s.carrier===0&&!s.parking&&s.held===0&&s.backing===0))
    &&(s.phase!==3||s.charge===0)
    &&(s.phase===3||s.charge===1)
    &&s.slots.every(t=>t>=0&&t<=s.issued)
    &&(!s.slots[0]||s.slots[0]!==s.slots[1]);
 }
 function transition(s,a){
  let n={...s,slots:[...s.slots]};
  switch(a.kind){
   case "pin":{
    if((s.phase!==0&&!(mutant==="pin_after_cancel"&&s.phase===1))||!s.carrier||s.parking||s.issued===3||s.slots[a.slot])return null;
    n.issued++;n.slots[a.slot]=n.issued;n.held++;break;
   }
   case "release":{
    const genOK=mutant==="ignore_generation"||a.g===s.g;
    const ticketOK=mutant==="ignore_ticket"||a.ticket===s.slots[a.slot];
    if(s.phase>=2||!genOK||!ticketOK||!s.slots[a.slot])return null;
    n.slots[a.slot]=0;n.held--;break;
   }
   case "park":
    if(s.phase!==0||!s.carrier||s.parking||s.epoch===2)return null;
    n.parking=true;break;
   case "quiesce":
    if(!s.carrier||(!s.parking&&s.phase!==1))return null;
    n.carrier=0;n.parking=false;break;
   case "resume":
    if(s.phase!==0||s.epoch===2||(!s.parking&&s.carrier!==0)||(!s.carrier&&s.parking))return null;
    if(s.carrier&&mutant!=="early_resume")return null;
    n.carrier=a.carrier;n.epoch++;n.parking=false;break;
   case "cancel":
    if(s.phase!==0)return null;
    n.phase=1;break;
   case "drop":
    if(s.phase!==1||s.carrier||s.parking||(s.held&&mutant!=="drop_pinned"))return null;
    n.phase=2;n.backing=0;break;
   case "refund":
    if(s.phase!==2)return null;
    n.phase=3;n.charge=0;break;
   case "restart":
    if(s.phase!==3||s.g===2)return null;
    n={...initial,g:s.g+1,slots:[0,0]};break;
   default:throw Error("unknown action");
  }
  return n;
 }
 const actions=[];
 for(let slot=0;slot<2;slot++){
  actions.push({kind:"pin",slot});
  for(let g=1;g<=2;g++)for(let ticket=1;ticket<=3;ticket++)actions.push({kind:"release",slot,g,ticket});
 }
 for(const kind of ["park","quiesce","cancel","drop","refund","restart"])actions.push({kind});
 for(const carrier of [1,2])actions.push({kind:"resume",carrier});
 function expectedRelease(s,a){return s.phase<2&&a.g===s.g&&s.slots[a.slot]!==0&&a.ticket===s.slots[a.slot];}
 for(let i=0;i<queue.length;i++){
  const {s,path}=queue[i];
  if(!invariant(s))throw Error("bad queued invariant");
  let enabled=0;
  for(const a of actions){
   const n=transition(s,a);
   let error=null;
   if(a.kind==="release"&&Boolean(n)!==expectedRelease(s,a))error="receipt identity";
   if(n){
    if(!invariant(n))error="physical accounting";
    if(a.kind==="pin"&&s.phase!==0)error="closed pin admission";
    if(a.kind==="resume"&&s.carrier!==0)error="overlapping carrier authority";
    if(a.kind==="release"&&(n.held!==s.held-1||n.slots[1-a.slot]!==s.slots[1-a.slot]))error="exactly one pin";
    if(a.kind==="refund"&&(s.held!==0||s.backing!==0||s.carrier!==0))error="premature refund";
   }
   if(error)return {status:"counterexample",error,path:[...path,a],states:queue.length,edges};
   if(!n){denied++;continue;}
   enabled++;edges++;if(a.kind==="restart")restarts++;if(a.kind==="release")releases++;
   const k=key(n);if(!seen.has(k)){seen.add(k);queue.push({s:n,path:[...path,a]});}
  }
  if(!enabled){terminals++;if(s.phase!==3||s.g!==2)throw Error("unexpected dead end");}
  // Constructive drain witness from every reached state: cancel, quiesce
  // carrier, release all current receipts, drop, refund. No fairness claim.
  let d=s;
  const apply=a=>{const next=transition(d,a);if(!next)throw Error("drain witness failed "+JSON.stringify({d,a}));d=next;};
  if(d.phase===0)apply({kind:"cancel"});
  if(d.phase===1){
   if(d.carrier)apply({kind:"quiesce"});
   for(let slot=0;slot<2;slot++)if(d.slots[slot])apply({kind:"release",slot,g:d.g,ticket:d.slots[slot]});
   apply({kind:"drop"});
  }
  if(d.phase===2)apply({kind:"refund"});
  if(d.phase!==3||d.held||d.backing||d.charge)throw Error("invalid drain witness");
  drainChecks++;
  if(queue.length>20000)throw Error("state budget exceeded");
 }
 return {status:"PASS_BOUNDED_MODEL",states:queue.length,edges,denied,terminals,restarts,releases,drainChecks};
}
const correct=explore();
if(correct.status!=="PASS_BOUNDED_MODEL")throw Error(JSON.stringify(correct));
const mutants={};
for(const m of ["ignore_generation","ignore_ticket","pin_after_cancel","early_resume","drop_pinned"]){
 const v=explore(m);
 if(v.status!=="counterexample")throw Error("mutant survived "+m);
 mutants[m]=v;
}
console.log(JSON.stringify({correct,mutants}));
