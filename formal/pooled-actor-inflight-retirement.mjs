// Abstract interleavings of two tenant-owned actor slots, two generations, one in-flight turn per actor.
// Spawn abstracts successful initialization. Drain is constructive assuming in-flight completion;
// this is not a scheduler fairness, native allocator, or implementation-refinement proof.
function verify(mutant="correct"){
  const blank=()=>({gen:0,phase:"free",busy:0,charge:0,backing:0,teardown:0});
  const initial=[blank(),blank()];
  const key=JSON.stringify, states=[initial], paths=[[]], seen=new Set([key(initial)]);
  const actions=[];
  for(let slot=0;slot<2;slot++)for(let owner=0;owner<2;owner++)for(let gen=1;gen<=2;gen++)for(const kind of ["spawn","admit","finish","close","force","teardown","drop","refund"]) actions.push({slot,owner,gen,kind});
  function step(s,a){
    const t=s[a.slot], n={...t};
    if(a.owner!==a.slot)return null;
    if(a.kind!=="spawn"&&a.gen!==t.gen&&!(mutant==="stale_finish"&&a.kind==="finish"))return null;
    switch(a.kind){
      case "spawn": if(t.phase!=="free"||a.gen!==t.gen+1)return null;Object.assign(n,{gen:a.gen,phase:"ready",busy:0,charge:1,backing:1,teardown:0});break;
      case "admit": if((t.phase!=="ready"&&!(mutant==="late_admit"&&t.phase==="closing"))||t.busy)return null;n.busy=1;break;
      case "finish": if(!t.busy||!["ready","closing","retiring"].includes(t.phase))return null;n.busy=0;break;
      case "close": if(t.phase!=="ready")return null;n.phase="closing";break;
      case "force": if(!["ready","closing"].includes(t.phase))return null;n.phase="retiring";break;
      case "teardown": if(t.phase!=="closing"||t.busy||t.teardown)return null;n.teardown=1;n.phase="retiring";break;
      case "drop": if(t.phase!=="retiring"||(t.busy&&mutant!=="drop_busy"))return null;n.phase="dropped";n.backing=0;break;
      case "refund": if(t.phase!=="dropped"&&!(mutant==="refund_live"&&t.phase==="retiring"))return null;n.phase="free";n.charge=0;break;
      default: throw Error("unknown action");
    }
    const out=s.slice();out[a.slot]=n;return out;
  }
  function valid(t){return t.charge===+(t.phase!=="free")&&t.backing===+(["ready","closing","retiring"].includes(t.phase))&&t.backing<=t.charge&&(!t.busy||t.backing===1)&&t.teardown<=1&&(!t.teardown||["retiring","dropped","free"].includes(t.phase));}
  let edges=0,denials=0,drains=0;
  for(let i=0;i<states.length;i++){
    const s=states[i];
    for(const a of actions){
      const n=step(s,a);if(!n){denials++;continue;}edges++;
      const t=s[a.slot];
      if(!n.every(valid)|| (a.kind==="admit"&&t.phase!=="ready") || (a.kind!=="spawn"&&a.gen!==t.gen) || (a.kind==="drop"&&t.busy) || (a.kind==="refund"&&t.backing) || key(n[1-a.slot])!==key(s[1-a.slot]))return {status:"counterexample",path:[...paths[i],a]};
      const k=key(n);if(!seen.has(k)){seen.add(k);states.push(n);paths.push([...paths[i],a]);}
    }
    let d=s;
    for(let slot=0;slot<2;slot++){
      const apply=kind=>{const n=step(d,{slot,owner:slot,gen:d[slot].gen,kind});if(!n)throw Error("missing drain step "+kind);d=n;};
      if(["ready","closing"].includes(d[slot].phase))apply("force");
      if(d[slot].busy)apply("finish");
      if(d[slot].phase==="retiring")apply("drop");
      if(d[slot].phase==="dropped")apply("refund");
    }
    if(d.some(t=>t.phase!=="free"||t.charge||t.backing||t.busy))throw Error("incomplete drain");
    drains++;
    if(states.length>100000)throw Error("state budget");
  }
  return {status:"PASS_BOUNDED_MODEL",states:states.length,edges,denials,drains};
}
function run(){
  const baseline=verify();if(baseline.status!=="PASS_BOUNDED_MODEL")throw Error(JSON.stringify(baseline));
  const mutants={};for(const m of ["stale_finish","late_admit","drop_busy","refund_live"]){const r=verify(m);if(r.status!=="counterexample")throw Error("surviving mutant "+m);mutants[m]=r;}
  return {baseline,mutants};
}
console.log(JSON.stringify(run()));
