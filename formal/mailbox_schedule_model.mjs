// Independent bounded mailbox policy model. Not runtime instrumentation or compiler parity evidence.
// Run: node formal/mailbox_schedule_model.mjs
// Abstract serialized transitions, one mailbox, ordered sender attempts, one consumer.
function exploreMailbox(counts, capacity, mutation = "none", stateLimit = 200000) {
  if (!Array.isArray(counts) || counts.length < 1 || counts.length > 3 ||
      counts.some(n => !Number.isInteger(n) || n < 1 || n > 3) ||
      !Number.isInteger(capacity) || capacity < 1 || capacity > 3 ||
      !Number.isInteger(stateLimit) || stateLimit < 1 || stateLimit > 200000 ||
      !["none","post_close_admission","drop_on_close","duplicate_delivery","early_retire"].includes(mutation))
    throw new Error("invalid model bounds");
  const total = counts.reduce((a,b)=>a+b,0);
  const offsets = counts.map((_,i)=>counts.slice(0,i).reduce((a,b)=>a+b,0));
  const initial = {next:counts.map(()=>0), queue:[], accepted:0, delivered:0, rejected:0, closed:false, retired:false};
  const key = s => JSON.stringify(s);
  const copy = s => ({...s,next:[...s.next],queue:[...s.queue]});
  const mask = q => q.reduce((a,b)=>a|(1<<b),0);
  function successors(s) {
    const out=[];
    for(let i=0;i<counts.length;i++){
      if(s.next[i]===counts[i]) continue;
      const id=offsets[i]+s.next[i], bit=1<<id;
      if(s.closed && !(mutation==="post_close_admission" && s.queue.length<capacity && !s.retired)){
        const t=copy(s);t.next[i]++;t.rejected|=bit;out.push([`reject:${id}`,t]);
      } else if(s.queue.length<capacity && !s.retired) {
        const t=copy(s);t.next[i]++;t.accepted|=bit;t.queue.push(id);out.push([`send:${id}`,t]);
      }
    }
    if(!s.closed){
      const t=copy(s);t.closed=true;
      if(mutation==="drop_on_close")t.queue=[];
      out.push(["close",t]);
    }
    if(s.queue.length && !s.retired){
      const t=copy(s),id=t.queue[0];
      if(mutation!=="duplicate_delivery")t.queue.shift();
      t.delivered|=1<<id;out.push([`deliver:${id}`,t]);
    }
    if(s.closed&&!s.retired&&(s.queue.length===0||mutation==="early_retire")){
      const t=copy(s);t.retired=true;out.push(["retire",t]);
    }
    return out;
  }
  function invariant(s) {
    let attempted=0;
    for(let i=0;i<counts.length;i++){
      if(s.next[i]<0||s.next[i]>counts[i])return "sender bounds";
      for(let j=0;j<s.next[i];j++)attempted|=1<<(offsets[i]+j);
    }
    const queued=mask(s.queue);
    if(s.queue.length>capacity||new Set(s.queue).size!==s.queue.length)return "queue capacity or duplicate";
    if((s.accepted&s.rejected)!==0||(s.accepted|s.rejected)!==attempted)return "attempt accounting";
    if((s.delivered&queued)!==0||(s.delivered|queued)!==s.accepted)return "accepted message conservation";
    if(s.retired&&(!s.closed||s.queue.length!==0))return "premature retirement";
    return null;
  }
  const nodes=[{s:initial,parent:-1,action:null}], seen=new Map([[key(initial),0]]);
  let transitions=0, terminals=0;
  function witness(index,action,reason){
    const actions=[action];
    while(nodes[index].parent!==-1){actions.push(nodes[index].action);index=nodes[index].parent;}
    actions.reverse();
    let replay=initial;
    for(const a of actions){const matches=successors(replay).filter(x=>x[0]===a);if(matches.length!==1)throw new Error("non-replayable witness");replay=matches[0][1];}
    return {status:"COUNTEREXAMPLE",reason,actions,states:nodes.length,transitions,terminals};
  }
  for(let i=0;i<nodes.length;i++){
    const s=nodes[i].s, edges=successors(s);
    if(!edges.length){
      if(!s.retired||s.next.some((n,j)=>n!==counts[j])||s.queue.length)
        return {status:"DEADLOCK",states:nodes.length,transitions,terminals};
      if((s.accepted|s.rejected)!==((1<<total)-1)||s.accepted!==s.delivered)throw new Error("bad terminal accounting");
      terminals++;
    }
    for(const [action,t] of edges){
      transitions++;
      const issue=invariant(t)||(s.closed&&(!t.closed||s.accepted!==t.accepted)?"admission after close":null)||
        ((s.delivered&~t.delivered)!==0?"delivery reversal":null);
      if(issue)return witness(i,action,issue);
      const k=key(t);
      if(!seen.has(k)){
        if(nodes.length>=stateLimit)return {status:"INCONCLUSIVE_STATE_LIMIT",states:nodes.length,transitions,terminals};
        seen.set(k,nodes.length);nodes.push({s:t,parent:i,action});
      }
    }
  }
  return {status:"NO_VIOLATION_IN_MODEL",states:nodes.length,transitions,terminals};
}

function selfTest(){
  const scenarios=[[1],[2],[3],[1,1],[1,2],[2,2],[3,3],[1,1,1],[2,2,2]];
  const totals={scenarios:0,states:0,transitions:0,terminals:0};
  for(const counts of scenarios)for(let cap=1;cap<=3;cap++){
    const a=exploreMailbox(counts,cap),b=exploreMailbox(counts,cap);
    if(a.status!=="NO_VIOLATION_IN_MODEL"||a.terminals<1||JSON.stringify(a)!==JSON.stringify(b))throw new Error(JSON.stringify({counts,cap,a,b}));
    totals.scenarios++;for(const k of ["states","transitions","terminals"])totals[k]+=a[k];
  }
  const controls={};
  for(const m of ["post_close_admission","drop_on_close","duplicate_delivery","early_retire"]){
    const r=exploreMailbox([2,2],2,m);
    if(r.status!=="COUNTEREXAMPLE"||!r.actions.length)throw new Error(JSON.stringify(r));
    controls[m]=r;
  }
  const bounded=exploreMailbox([2,2],2,"none",1);
  if(bounded.status!=="INCONCLUSIVE_STATE_LIMIT")throw new Error("limit falsely passed");
  let invalid=false;try{exploreMailbox([4],1)}catch{invalid=true}if(!invalid)throw new Error("invalid bounds accepted");
  return {totals,controls,bounded};
}

console.log(JSON.stringify(selfTest(), null, 2));
