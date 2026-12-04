// Independent bounded quota-receipt replay model. MATCH validates supplied accounting only, not trace completeness or runtime authenticity.
function checkLifetimeReplay(initial, records) {
  if (!Number.isSafeInteger(initial) || initial<1 || initial>100000000 || !Array.isArray(records) || records.length>65536)
    throw new Error("invalid replay bounds");
  let remaining=initial;
  for(let i=0;i<records.length;i++){
    const e=records[i];
    if(!e || e.sequence!==i || !Number.isSafeInteger(e.requested) || e.requested<0 || e.requested>100000000 ||
       !Number.isSafeInteger(e.unused) || !Number.isSafeInteger(e.granted) || !Number.isSafeInteger(e.remaining))
      return {status:"DIVERGED",index:i,reason:"invalid event"};
    const granted=Math.min(e.requested,remaining);
    if(remaining===0 || e.granted!==granted || e.unused < -1 || e.unused>granted)
      return {status:"DIVERGED",index:i,reason:"admission or receipt"};
    const next=remaining-(granted-Math.max(0,e.unused));
    if(e.remaining!==next)return {status:"DIVERGED",index:i,reason:"balance"};
    remaining=next;
  }
  return {status:"MATCH",remaining};
}
function selfTest(){
  let valid=0,invalid=0;
  for(let initial=1;initial<=16;initial++)for(let request=0;request<=17;request++){
    const g=Math.min(initial,request);
    for(let u=-1;u<=g;u++){
      const remaining=initial-g+Math.max(0,u);
      const e={sequence:0,requested:request,granted:g,unused:u,remaining};
      const match=checkLifetimeReplay(initial,[e]);
      if(match.status!=="MATCH"||match.remaining!==remaining)throw Error("valid receipt rejected");
      valid++;
      for(const changed of [{...e,remaining:remaining+1},{...e,granted:g+1},{...e,unused:g+1},{...e,sequence:1}]){
        if(checkLifetimeReplay(initial,[changed]).status!=="DIVERGED")throw Error("mutation accepted");
        invalid++;
      }
      if(remaining===0){
        const after={sequence:1,requested:1,granted:0,unused:0,remaining:0};
        if(checkLifetimeReplay(initial,[e,after]).status!=="DIVERGED")throw Error("terminal resurrection");
        invalid++;
      }
    }
  }
  const trace=[{sequence:0,requested:4,granted:4,unused:1,remaining:7},{sequence:1,requested:2,granted:2,unused:-1,remaining:5},{sequence:2,requested:8,granted:5,unused:0,remaining:0}];
  const a=checkLifetimeReplay(10,trace),b=checkLifetimeReplay(10,trace);
  if(a.status!=="MATCH"||a.remaining!==0||JSON.stringify(a)!==JSON.stringify(b))throw Error("replay failed");
  if(checkLifetimeReplay(10,[trace[1],trace[0],trace[2]]).status!=="DIVERGED")throw Error("reordered trace accepted");
  return {valid,invalid,sequenceReplay:a};
}
console.log(JSON.stringify(selfTest(),null,2));
