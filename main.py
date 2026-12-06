import urllib.request as R,json,os
U=os.environ["MAKEFUN_ENV_URL"]
def PT(p,b):return json.load(R.urlopen(R.Request(U+p,json.dumps(b).encode(),{"content-type":"application/json"})))
SN,ST,JP=[],[[]for _ in range(32)],[[]for _ in range(32)]
for q in range(32):
 r=q>>2;f=(q&3)*2+(r&1);SN.append("abcdefgh"[f]+str(r+1))
 for d,(dr,df)in enumerate(((1,-1),(1,1),(-1,-1),(-1,1))):
  r1,f1,r2,f2=r+dr,f+df,r+2*dr,f+2*df
  if 0<=r1<8>f1>=0:s1=r1*4+(f1>>1);ST[q].append((d<2,s1,1<<s1))
  if 0<=r2<8>f2>=0:md,ds=r1*4+(f1>>1),r2*4+(f2>>1);JP[q].append((d<2,md,ds,1<<md,1<<ds))
MA,INF,W_,bc=0xFFFFFFFF,30000,(0,4,7,10,14,22),int.bit_count
def PP(s):p=s.split();z=[sum((c==x)<<i for i,c in enumerate(p[0]))for x in"bBwW"];return(*z,0,int(p[2]))if p[1]=="b"else(z[2],z[3],z[0],z[1],1,int(p[2]))
def GM(m,k,o,O,t,co):
 op=o|O;E=~(m|k|op)&MA;M=[]
 def CD(q,ik,c0,e0,cm,ck,ph,sb):
  ex=0
  for fw,md,ds,m1,d1 in JP[q]:
   if(ik or fw==(t<1))and c0&m1 and e0&d1:
    ex=1;ncm,nck=cm|(m1&o),ck|(m1&O)
    if not ik and(ds>27 if t<1 else ds<4):M.append((o^ncm,O^nck,m^sb,k|d1,len(ph),1,ph+(ds,)))
    else:CD(ds,ik,c0^m1,e0|m1,ncm,nck,ph+(ds,),sb)
  if not ex and len(ph)>1:eb=1<<ph[-1];M.append((o^cm,O^ck,m if ik else m^sb|eb,k^sb|eb if ik else k,len(ph)-1,0,ph))
 x=m|k
 while x:sb=x&-x;x^=sb;q=sb.bit_length()-1;CD(q,k&sb,op,E|sb,0,0,(q,),sb)
 if M or co:return M,bool(M)
 x=m|k
 while x:
  sb=x&-x;x^=sb;q=sb.bit_length()-1;ik=k&sb
  for fw,ds,db in ST[q]:
   if(ik or fw==(t<1))and E&db:
    pr=0 if ik else(ds>27 if t<1 else ds<4)
    M.append((o,O,m if ik else(m^sb if pr else m^sb|db),k^sb|db if ik else(k|db if pr else k),0,pr,(q,ds)))
 return M,0
def EV(m,k,o,O,t):
 b,B,w,W=(m,k,o,O)if t<1 else(o,O,m,k);u0,u1,u2,u3=bc(b),bc(B),bc(w),bc(W);tot=u0+u1+u2+u3
 df=(u0-u2)*100+(u1-u3)*155;s=df+(df*(24-tot))//16+12*((u1>0 and u3<1)-(u3>0 and u1<1))
 for mk,a,b_ in((0x66000,10,16),(0x699600,5,10),(0x81818181,-4,-8)):s+=(bc(b&mk)-bc(w&mk))*a+(bc(B&mk)-bc(W&mk))*b_
 if u2:s+=bc(b&15)*7+10*((b&10)==10)
 if u0:s-=bc(w>>28)*7+10*((w>>28&5)==5)
 for i in(1,2,3,4,5):s+=(bc(b>>4*i&15)-bc(w>>4*(6-i)&15))*W_[i]
 if tot<9 and abs(df)>49:
  wk=B if df>0 else W;ls=(w|W)if df>0 else(b|B)
  if wk and ls:
   ds=sum(min(abs((q1>>2)-(q2>>2))+abs((q1&3)*2-(q2&3)*2)for q2 in range(32)if ls>>q2&1)for q1 in range(32)if wk>>q1&1)
   mp=bc(ls&0x81818181)*12-ds*5;s+=mp if df>0 else -mp
 return(s+4)if t<1 else 4-s
TT,HT,KL,G={},{},[0]*99,[0,0,13000]
def S(m,k,o,O,t,c,D,A,B,pl):
 if G[1]:return 0
 G[0]+=1
 if G[0]>=G[2]:G[1]=1;return 0
 if c>39:return 0
 ky=(m,k,o,O,t);tm=0
 if en:=TT.get(ky):
  ed,ef,ev,tm=en
  if ed>=D and pl and(ef<1 or(ef<2 and ev>=B)or(ef>1 and ev<=A)):return ev
 M,ic=GM(m,k,o,O,t,D<1)
 if not ic and D<1:return EV(m,k,o,O,t)
 if not M:return-INF+pl
 nd=0 if D<1 else D-1+(len(M)<2 and pl<24);k1=KL[pl]
 if len(M)>1:M.sort(key=lambda v:-(1e7 if v[6]==tm else 1e6+v[4]*99 if v[4]else 1e5 if v[5]else 9e4 if v[6]==k1 else HT.get((t,v[6][0],v[6][-1]),0)))
 oa,bv,bmv=A,-INF-1,M[0][6]
 for i,v in enumerate(M):
  a0,a1,a2,a3,nc0,np0,ph=v;nnc=0 if nc0 else c+1
  if i<1:val=-S(a0,a1,a2,a3,t^1,nnc,nd,-B,-A,pl+1)
  else:
   rd=D>3 and i>3 and not ic and not np0 and ph!=k1
   val=-S(a0,a1,a2,a3,t^1,nnc,nd-rd,-A-1,-A,pl+1)
   if not G[1]and val>A and(rd or val<B):val=-S(a0,a1,a2,a3,t^1,nnc,nd,-B,-A,pl+1)
  if G[1]:return 0
  if val>bv:bv,bmv=val,ph
  if val>A:
   A=val
   if A>=B:
    if not nc0:KL[pl]=ph;hk=(t,ph[0],ph[-1]);HT[hk]=HT.get(hk,0)+D*D
    break
 if len(TT)>1e5:TT.clear()
 TT[ky]=(D,(bv>=B)+(bv<=oa)*2,bv,bmv);return bv
def CM(ps,lm):
 if len(lm)<2:return lm[0]
 m,k,o,O,t,c=PP(ps);G[2]=7500 if len(lm)<3 else(10000 if bc(m|k|o|O)<9 else 13000);G[0]=G[1]=0
 if len(HT)>1e4:HT.clear()
 KL[:]=[0]*99;bp=0
 for d in range(1,30):
  val=S(m,k,o,O,t,c,d,-INF,INF,0)
  if G[1]:break
  if en:=TT.get((m,k,o,O,t)):bp=en[3]
  if abs(val)>INF-100:break
 if bp:
  mv="".join(SN[q]for q in bp)
  if mv in lm:return mv
 return lm[0]
while(g:=PT("/game",{}))["status"]!="done":
 while g["status"]=="your_move":g=PT("/move",{"game":g["game"],"move":CM(g["position"],g["legal_moves"])})
