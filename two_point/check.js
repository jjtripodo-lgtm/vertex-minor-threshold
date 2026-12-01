// Exact literal finite-field replay; node check.js
function check(){
  function parity(x){let p=0;while(x){p^=1;x&=x-1;}return p;}
  function symp(x,y,n){let mask=(1<<n)-1;return parity(((x&mask)&(y>>n))^((y&mask)&(x>>n)));}
  function spaces(n,ambient,dim,isotropic){
    let prev=[[0]];
    for(let j=0;j<dim;j++){
      let next=new Map();
      for(let S of prev)for(let v=1;v<(1<<ambient);v++){
        if(S.includes(v)|| (isotropic&&S.some(x=>symp(x,v,n))))continue;
        let T=S.concat(S.map(x=>x^v)).sort((a,b)=>a-b);
        next.set(T.join(","),T);
      }
      prev=[...next.values()];
    }
    return prev;
  }
  function G(n,k){if(n<0||k<0||k>n)return 0n;let a=1n,b=1n;for(let i=0;i<k;i++){a*=(1n<<BigInt(n-i))-1n;b*=(1n<<BigInt(k-i))-1n;}if(a%b!==0n)throw Error("Gaussian integrality");return a/b;}
  function T(n){let a=1n;for(let i=1;i<=n;i++)a*=1n+(1n<<BigInt(i));return a;}
  function completions(m,d){
    if(m<0||d<0||d>m)throw Error("bad quotient");
    let a=1n<<BigInt(m*(m+1)/2),b=1n;
    for(let j=1;j<=Math.ceil(d/2);j++){let q=1n<<BigInt(2*j-1);a*=q-1n;b*=q;}
    if(a%b!==0n)throw Error("completion integrality");
    return a/b;
  }
  let lines=[],strata=0,pairs=0,validPairs=0,positiveStrata=0;
  for(let n=1;n<=4;n++){
    let Ls=spaces(n,2*n,n,true);
    if(BigInt(Ls.length)!==T(n))throw Error("enumeration count");
    let Ps=Array.from({length:n+1},(_,k)=>spaces(n,n,k,false));
    for(let h=0;h<=n;h++){
      let r=n-h,mask=(1<<h)-1;
      let qmap=x=>((x&mask)<<n)|(x&~mask);
      let Qset=new Set(Array.from({length:1<<n},(_,i)=>qmap(i)));
      let cnt=new Map(),scnt=new Map();
      for(let L of Ls){
        let C=L.filter(x=>x<(1<<n)),D=L.filter(x=>Qset.has(x)),s=Math.log2(C.filter(x=>D.includes(x)).length);
        let key=[C.join(","),D.join(",")].join("|"),sk=[Math.log2(C.length),Math.log2(D.length),s].join(",");
        cnt.set(key,(cnt.get(key)||0)+1);scnt.set(sk,(scnt.get(sk)||0)+1);
      }
      for(let k=0;k<=n;k++)for(let ell=0;ell<=n;ell++){
        for(let s=0;s<=Math.min(k,ell);s++){
          let actual=BigInt(scnt.get([k,ell,s].join(","))||0),pred=0n;
          let m=n-k-ell+s,d=h-k-ell+2*s;
          if(s<=r&&m>=0&&d>=0&&d<=m&&k-s<=h&&ell-s<=h-k+s){
            pred=G(r,s)*G(h,k-s)*G(h-k+s,ell-s)*(1n<<BigInt((r-s)*(k+ell-2*s)))*completions(m,d);
          }
          if(actual!==pred)throw Error(`stratum ${n},${h},${k},${ell},${s}: ${actual} != ${pred}`);
          strata++;if(pred>0n)positiveStrata++;
        }
        for(let C of Ps[k])for(let Du of Ps[ell]){
          let D=Du.map(qmap).sort((a,b)=>a-b);
          let S=C.filter(x=>D.includes(x));
          let valid=C.filter(x=>Qset.has(x)).length===S.length&&D.filter(x=>x<(1<<n)).length===S.length&&C.every(x=>D.every(y=>!symp(x,y,n)));
          let actual=BigInt(cnt.get([C.join(","),D.join(",")].join("|"))||0),pred=0n;
          if(valid){let s=Math.log2(S.length);pred=completions(n-k-ell+s,h-k-ell+2*s);validPairs++;}
          if(actual!==pred)throw Error("kernel-pair disagreement");
          pairs++;
        }
      }
    }
    lines.push(`n=${n}: ${Ls.length} Lagrangians, all ${n+1} frame distances PASS`);
  }
  lines.push(`exact kernel pairs ${pairs}; valid ${validPairs}; dimension strata ${strata}; nonzero ${positiveStrata}; all PASS`);
  return lines.join("\n")+"\n";
}
console.log(check().trimEnd());
