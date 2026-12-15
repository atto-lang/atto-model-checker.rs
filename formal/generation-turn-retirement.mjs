// Generation AND turn identity: an old completion within the same actor
// incarnation must not release the next turn. Finite serialized host model.
// Cancellation is logical; only exact physical acknowledgment clears busy.
// No fairness, distributed delivery, or runtime refinement is assumed.
function verify(mutant="none"){
  const initial={generation:0,tenant:0,phase:"free",issued:0,busy:0,cancel:false};
  const actions=[];
  for(let tenant=1;tenant<=2;tenant++)for(let gen=1;gen<=2;gen++){
    actions.push({kind:"spawn",tenant,gen,turn:0});
    for(let turn=1;turn<=2;turn++)for(const kind of ["admit","cancel","ack"])actions.push({kind,tenant,gen,turn});
    for(const kind of ["close","drop","refund"])actions.push({kind,tenant,gen,turn:0});
  }
  function step(s,a){
    if(a.kind==="spawn"){
      if(s.phase!=="free"||a.gen!==s.generation+1)return null;
      return {generation:a.gen,tenant:a.tenant,phase:"ready",issued:0,busy:0,cancel:false};
    }
    if(s.phase==="free"||a.tenant!==s.tenant&&mutant!=="tenant"||a.gen!==s.generation&&mutant!=="generation")return null;
    const n={...s};
    switch(a.kind){
      case "admit":
        if(s.phase!=="ready"||s.busy||a.turn!==s.issued+1&&mutant!=="reuse")return null;
        n.issued=a.turn;n.busy=a.turn;n.cancel=false;break;
      case "cancel":
        if(!s.busy||s.cancel||a.turn!==s.busy)return null;
        n.cancel=true;if(mutant==="cancel_as_ack")n.busy=0;break;
      case "ack":
        if(!s.busy||a.turn!==s.busy&&mutant!=="turn")return null;
        n.busy=0;n.cancel=false;break;
      case "close":
        if(s.phase!=="ready")return null;
        n.phase="closing";break;
      case "drop":
        if(s.phase!=="closing"||s.busy&&mutant!=="drop_busy")return null;
        n.phase="dropped";break;
      case "refund":
        if(s.phase!=="dropped")return null;
        n.phase="free";n.tenant=0;n.issued=0;n.cancel=false;break;
      default:throw Error("unknown action");
    }
    return n;
  }
  const key=JSON.stringify,states=[initial],seen=new Set([key(initial)]),paths=[[]];
  let edges=0,denied=0,drains=0,rankChecks=0;
  function rank(s){return s.phase==="free"?0:s.phase==="dropped"?1:s.phase==="closing"?2+Number(!!s.busy):4+Number(!!s.busy)}
  for(let i=0;i<states.length;i++){
    const s=states[i];
    for(const a of actions){
      const n=step(s,a);
      if(!n){denied++;continue}
      edges++;
      const invalid=(a.kind!=="spawn"&&(a.gen!==s.generation||a.tenant!==s.tenant))
        ||(a.kind==="ack"&&a.turn!==s.busy)
        ||(a.kind==="admit"&&a.turn!==s.issued+1)
        ||(a.kind==="cancel"&&n.busy!==s.busy)
        ||(a.kind==="drop"&&s.busy!==0)
        ||(n.busy!==0&&(!["ready","closing"].includes(n.phase)||n.busy!==n.issued))
        ||(n.cancel&&!n.busy);
      if(invalid)return {counterexample:[...paths[i],a],before:s,after:n};
      const k=key(n);
      if(!seen.has(k)){seen.add(k);states.push(n);paths.push([...paths[i],a])}
    }
    // Constructive drain under explicit acknowledgment availability, not
    // inevitable execution: close -> exact ack -> physical drop -> refund.
    let d=s;
    const apply=(kind,turn=0)=>{
      const n=step(d,{kind,tenant:d.tenant,gen:d.generation,turn});
      if(!n||rank(n)>=rank(d))throw Error("invalid drain ranking");
      rankChecks++;d=n;
    };
    if(d.phase==="ready")apply("close");
    if(d.busy)apply("ack",d.busy);
    if(d.phase==="closing")apply("drop");
    if(d.phase==="dropped")apply("refund");
    if(d.phase!=="free"||d.busy)throw Error("incomplete drain");
    drains++;
    if(states.length>10000)throw Error("state budget");
  }
  return {states:states.length,edges,denied,drains,rankChecks};
}
const baseline=verify(),mutants={};
for(const m of ["tenant","generation","turn","reuse","cancel_as_ack","drop_busy"]){
  const r=verify(m);if(!r.counterexample)throw Error("mutant survived: "+m);
  mutants[m]=r.counterexample;
}
console.log(JSON.stringify({scope:"SERIALIZED_GENERATION_TURN_MODEL_ONLY",baseline,mutants}));

function replayWitnesses(){
  // This focused trace checks the exact identity predicate independently
  // of the general interleaving search and includes an actual retired turn.
  const accepts=(active,receipt)=>active.tenant===receipt.tenant&&
    active.generation===receipt.generation&&active.turn===receipt.turn;
  const first={tenant:1,generation:1,turn:1};
  const second={tenant:1,generation:1,turn:2};
  const next={tenant:1,generation:2,turn:1};
  if(!accepts(first,first)||!accepts(second,second)||!accepts(next,next)
    ||accepts(second,first)||accepts(next,first))throw Error("receipt replay");
  const monotonic=(issued,requested)=>requested>0&&requested===issued+1;
  if(monotonic(2,1)||monotonic(2,2)||!monotonic(2,3))throw Error("turn reuse");
  return {sameGenerationReplay:"REJECT",previousGenerationReplay:"REJECT",sameTurnReuse:"REJECT"};
}
console.log(JSON.stringify(replayWitnesses()));
