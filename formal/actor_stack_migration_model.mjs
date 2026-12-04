// Bounded actor execution authority model: one incarnation, one execution, two carriers, two suspensions, four fuel units. No actual backend or concurrency refinement claim.
function exploreMigration(mutation="none"){
 const init={phase:"running",generation:1,execution:1,carrier:1,epoch:1,ticket:0,issued:0,depth:1,bytes:2,fuel:4,spent:0,stopped:false};
 const key=s=>JSON.stringify(s);
 const q=[{s:init,path:[]}], seen=new Set([key(init)]);
 let edges=0,denials=0,retired=0;
 function options(s){
   const out=[];function add(name,n){out.push([name,n])}
   if(s.phase==="running"){
     if(s.fuel>0)add("debit",{...s,fuel:s.fuel-1,spent:s.spent+1});
     if(s.depth<2&&s.bytes+2<=4)add("push",{...s,depth:s.depth+1,bytes:s.bytes+2});
     if(s.depth>0)add("pop",{...s,depth:s.depth-1,bytes:s.bytes-2});
     if(s.depth>0&&s.issued<2)add("suspend",{...s,phase:"parking",ticket:s.issued+1,issued:s.issued+1});
     if(s.depth===0)add("finish",{...s,phase:"retired",carrier:0,stopped:true});
   }
   if(s.phase==="parking")add("quiesce",{...s,phase:"parked",carrier:0});
   if(s.phase==="parked" || (mutation==="early_resume"&&s.phase==="parking")){
     for(const carrier of [1,2])add("resume:"+carrier,{...s,phase:"running",carrier,epoch:s.epoch+1,ticket:mutation==="retain_ticket"?s.ticket:0,fuel:mutation==="refill"?4:s.fuel});
   }
   if(s.phase==="running"&&mutation==="retain_ticket"&&s.ticket>0)add("replay",{...s,epoch:s.epoch+1});
   if(s.phase!=="retired")add("stop",{...s,phase:"retired",carrier:0,ticket:0,depth:0,bytes:0,stopped:true});
   for(const request of ["stale-ticket","foreign-generation","foreign-execution","stale-epoch","foreign-carrier"]){
     if(mutation==="foreign_generation"&&s.phase==="parked"&&request==="foreign-generation")add(request,{...s,phase:"running",generation:2,carrier:2,ticket:0,epoch:s.epoch+1});
     else denials++;
   }
   return out;
 }
 for(let i=0;i<q.length;i++){
   const {s,path}=q[i];
   if(s.phase==="retired")retired++;
   for(const [action,n] of options(s)){
     edges++;
     let fault=null;
     if(n.fuel+n.spent!==4||n.fuel>s.fuel)fault="fuel conservation";
     if(n.generation!==1||n.execution!==1)fault="execution identity";
     if(n.bytes!==2*n.depth||n.depth<0||n.depth>2)fault="frame accounting";
     if(n.phase==="running"&&(n.carrier===0||n.ticket!==0))fault="exclusive one-shot authority";
     if(n.phase==="parked"&&(n.carrier!==0||n.ticket===0))fault="parked authority";
     if(action.startsWith("resume")&&(s.phase!=="parked"||s.carrier!==0||n.depth!==s.depth||n.bytes!==s.bytes))fault="resume before quiescence or changed frames";
     if(s.stopped&&!n.stopped)fault="resurrection";
     if(fault)return {status:"counterexample",fault,path:[...path,action],states:q.length,edges};
     const k=key(n);if(!seen.has(k)){seen.add(k);q.push({s:n,path:[...path,action]});}
     if(q.length>100000)throw Error("state cap reached");
   }
 }
 return {status:"verified bounded model",states:q.length,edges,denials,retired};
}
function selfTest(){const correct=exploreMigration();if(correct.status!=="verified bounded model")throw Error(JSON.stringify(correct));const mutants={};for(const m of ["early_resume","retain_ticket","refill","foreign_generation"]){const r=exploreMigration(m);if(r.status!=="counterexample")throw Error("mutation survived "+m);mutants[m]=r;}return {correct,mutants};}
console.log(JSON.stringify(selfTest(),null,2));
