function run(input) {
  const start=Date.now(), groups=new Map(), reduced=new Map(), exps=new Map();
  function need(cond, msg) { if(!cond) throw Error(msg); }
  function limit(){ need(Date.now()-start<90000,"90-second budget reached"); }
  function group(k) {
    if(groups.has(k)) return groups.get(k);
    const words=[];
    function visit(p,mask){
      if(p.length===k){words.push(p);return;}
      for(let j=0;j<k;j++)if(!(mask>>j&1))visit([...p,j],mask|1<<j);
    }
    visit([],0);
    const id=new Map(words.map((p,i)=>[p.join(""),i]));
    const inv=words.map(p=>p.map((_,i)=>p.indexOf(i)));
    const value={words,id,inv,invId:inv.map(p=>id.get(p.join(""))),mul:null,conj:null};
    groups.set(k,value); return value;
  }
  function tables(k){
    const g=group(k);
    if(g.mul) return g;
    const n=g.words.length;
    g.mul=new Uint16Array(n*n);g.conj=new Uint16Array(n*n);
    for(let i=0;i<n;i++)for(let j=0;j<n;j++)
      g.mul[i*n+j]=g.id.get(g.words[j].map(t=>g.words[i][t]).join(""));
    for(let i=0;i<n;i++)for(let j=0;j<n;j++)
      g.conj[i*n+j]=g.mul[g.mul[i*n+j]*n+g.invId[i]];
    return g;
  }
  function cmp(a,b){for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;}
  function key(k,w){return k?`${k}:${w.join(",")}`:"1";}
  function norm(k,w){
    const g=tables(k), n=g.words.length, counts=new Map();
    for(const j of w) counts.set(j,(counts.get(j)||0)+1);
    const top=Math.max(...counts.values());let best=null;
    for(const [j,c] of counts)if(c===top){
      const shifted=w.map(p=>g.mul[g.invId[j]*n+p]);
      for(const a of [shifted,shifted.map(t=>g.invId[t])]){
        for(let s=0;s<n;s++){
          const b=a.map(p=>g.conj[s*n+p]).sort((x,y)=>x-y);
          if(best===null||cmp(b,best)<0)best=b;
        }
      }
    }
    return best;
  }
  function reduce(k,w){
    const token=key(k,w);
    if(reduced.has(token))return reduced.get(token);
    const g=group(k), p=w.map(j=>g.words[j]); let out;
    for(let i=0;i<k&&!out;i++){
      const count=new Uint8Array(k);
      for(const v of p) count[v[i]]++;
      const j=count.findIndex(c=>c>=6);
      if(j<0) continue;
      if(k===1){out={token:"1",e:11-count[j],k:0,w:[]};break;}
      const r=group(k-1);
      const next=p.map(v=>r.id.get(v.filter((_,x)=>x!==i).map(y=>y===j?v[i]:y).map(y=>y-(y>j)).join(""))).sort((x,y)=>x-y);
      const inner=reduce(k-1,next);
      out={...inner,e:inner.e+11-count[j]};
    }
    if(!out){const a=norm(k,w);out={token:key(k,a),e:0,k,w:a};}
    reduced.set(token,out);return out;
  }
  const vals=new Map(input.assignment.map(([[k,w],v])=>[key(k,w),v]));
  vals.set("1","1");need(vals.size===124,"123 archived coordinates");
  function fraction(s){
    const [a,b="1"]=s.split("/");return [BigInt(a),BigInt(b)];
  }
  function exactKnown(d){return vals.has(d.token)?fraction(vals.get(d.token)):null;}
  function bitcount(x){let n=0;while(x){x&=x-1;n++;}return n;}
  function part(k,w,mask,independent=false){
    const n=bitcount(mask), g=group(k), h=group(n);
    const members=Array.from({length:2*k},(_,i)=>i).filter(i=>mask>>i&1);
    const track=Object.fromEntries(members.map((t,i)=>[t,i]));
    const words=w.map(j=>{
      const p=g.words[j];
      let mapping;
      if(independent){
        const links=new Map(p.map((b,a)=>[a,k+b]));
        const backward=new Map([...links].map(([a,b])=>[b,a]));
        mapping=members.map(u=>{
          const v=(u<k?links:backward).get(u);
          return track[v]??track[u];
        });
      } else {
        mapping=members.map((_,i)=>i);
        for(let i=0;i<k;i++){
          const a=track[i],b=track[k+p[i]];
          if(a!==undefined&&b!==undefined){mapping[a]=b;mapping[b]=a;}
        }
      }
      return h.id.get(mapping.join(""));
    }).sort((a,b)=>a-b);
    return reduce(n,words);
  }
  function mirror(k,w){
    const g=group(k), perms=w.map(j=>g.words[j]);
    for(let f=0;f<g.words.length;f++){
      const v=g.inv[f];
      const rel=perms.map(p=>p.map(j=>v[j]));
      if(rel.some(p=>p.some((j,i)=>p[j]!==i)))continue;
      for(let m=1;m<1<<k;m++){
        if(rel.every(p=>p.every((j,i)=>i===j||((m>>i^m>>j)&1)))){
          let side=m;
          for(let i=0;i<k;i++)if(!(m>>i&1)) side|=1<<(k+g.words[f][i]);
          return {f,side};
        }
      }
    }
    return null;
  }
  function exponent(d,explicit=false){
    if(!explicit&&exps.has(d.token))return exps.get(d.token);
    const k=d.k, n=2*k, all=1<<n, adj=new Uint8Array(n*n);
    const edges=[];
    for(const j of d.w)for(let x=0;x<k;x++){
      const y=k+group(k).words[j][x];
      adj[x*n+y]++;adj[y*n+x]++;edges.push([x,y]);
    }
    const width=new Uint8Array(all), best=new Uint8Array(all), score=new Uint8Array(all);
    for(let m=1;m<all;m++){
      if(explicit){width[m]=edges.reduce((total,[x,y])=>total+((m>>x^m>>y)&1),0);}
      else{
        const v=31-Math.clz32(m&-m), rest=m&(m-1);
        let prev=0;
        for(let s=rest;s;s&=s-1)prev+=adj[v*n+31-Math.clz32(s&-s)];
        width[m]=width[rest]+11-2*prev;
      }
      let max=0, min=255;
      for(let s=m;s;s&=s-1){
        const rest=m^(s&-s), delta=width[m]-width[rest];
        max=Math.max(max,score[rest]+(11-Math.abs(delta))/2);
        min=Math.min(min,best[rest]+Math.abs(delta));
      }
      best[m]=min;score[m]=max;
    }
    const exp=11*k-best[all-1]/2;
    need(exp===score[all-1],"width recurrence disagrees");
    exps.set(d.token,exp);return exp;
  }
  function optimal(d){
    const p=exactKnown(d);
    if(p)return {square:[p[0]**2n,p[1]**2n*3n**BigInt(2*d.e)],fixed:true,negative:p[0]<0n};
    const e=exponent(d);
    return {square:[1n,3n**BigInt(e+2*d.e)],fixed:false,width:e};
  }
  function raw(o){return {terminal:o.k?[o.k,o.w]:[],splice:o.e};}
  const counts={centers:0,reflection_squares:0,negative_squares:0,splits:0,
                 both_diagonals_pinned:0,negative_diagonal_splits:0,failed_envelopes:0};
  let firstSquare=null,firstSplit=null;
  const assigned=new Map();
  let inwardFailures=0;
  function completedDiagonal(d){
    let v=exactKnown(d);
    if(!v){
      if(!assigned.has(d.token)){
        const e=exponent(d);
        need(exponent(d,true)===e,'independent raw width mismatch');
        const factor=e%2?[577350269n,1000000000n]:[1n,1n];
        v=[factor[0],factor[1]*3n**BigInt(Math.floor(e/2))];
        need(v[0]**2n*3n**BigInt(e)<=v[1]**2n,'inward radius exceeded');
        assigned.set(d.token,v);
      }
      v=assigned.get(d.token);
    }
    return [v[0],v[1]*3n**BigInt(d.e)];
  }
  for(const [[k,w],v] of input.assignment){
    limit();counts.centers++;
    need(reduce(k,w).token===key(k,w),"archived terminal mismatch");
    const m=mirror(k,w);
    if(m){
      counts.reflection_squares++;
      if(fraction(v)[0]<0n){
        counts.negative_squares++;
        if(!firstSquare){
          const d=part(k,w,m.side,true);
          need(d.token===key(k,w)&&d.e===0,"direct mirror reduction disagrees");
          firstSquare={center:[k,w],value:v,mirror:group(k).words[m.f],half_mask:m.side};
        }
      }
    }
    const [a,b]=fraction(v), all=(1<<(2*k))-1;
    for(let mask=1;mask<all;mask+=2){
      if(bitcount(mask)>6||bitcount(all^mask)>6)continue;
      counts.splits++;
      need(2*counts.splits<=120000,"diagram budget reached");
      if(counts.splits%256===0)limit();
      const x=part(k,w,mask), y=part(k,w,all^mask);
      if(vals.has(x.token)&&vals.has(y.token))counts.both_diagonals_pinned++;
      const x2=part(k,w,mask,true), y2=part(k,w,all^mask,true);
      need(x.token===x2.token&&x.e===x2.e&&y.token===y2.token&&y.e===y2.e,"raw doubled mismatch");
      const [ax,bx]=completedDiagonal(x), [ay,by]=completedDiagonal(y);
      if(ax<0n||ay<0n||a*a*bx*by>b*b*ax*ay)inwardFailures++;
      const X=optimal(x),Y=optimal(y);
      if(X.negative||Y.negative)counts.negative_diagonal_splits++;
      const [nx,dx]=X.square,[ny,dy]=Y.square;
      const diff=a**4n*dx*dy-b**4n*nx*ny;
      if(diff>0n&&!(X.negative||Y.negative)){
        counts.failed_envelopes++;
        if(!firstSplit){
          const x2=part(k,w,mask,true), y2=part(k,w,all^mask,true);
          need(x.token===x2.token&&x.e===x2.e&&y.token===y2.token&&y.e===y2.e,"raw doubled mismatch");
          for(const [d,r] of [[x,X],[y,Y]])if(!r.fixed)need(exponent(d,true)===r.width,"raw width mismatch");
          firstSplit={center:[k,w],value:v,half_mask:mask,diagonals:[raw(x),raw(y)],
                      squared_caps:[`${nx}/${dx}`,`${ny}/${dy}`],widths:[X.width??null,Y.width??null],
                      fourth_power_gap:`${diff}/${b**4n*dx*dy}`};
        }
      }
    }
  }
  return {counts,distinct_widths:exps.size,rational_diagonals:{new_coordinates:assigned.size,failed_splits:inwardFailures},first_negative_square:firstSquare,first_split:firstSplit};
}

import("node:fs").then(({readFileSync}) => {
  if (process.argv.length!==3) throw Error("supply the pinned JSON path");
  console.log(JSON.stringify(run(JSON.parse(readFileSync(process.argv[2],"utf8"))),null,2));
});
