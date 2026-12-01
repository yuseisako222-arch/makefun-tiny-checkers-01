from http.client import HTTPConnection
from urllib.parse import urlsplit
from json import dumps,load
from os import environ

B=[1<<i for i in range(32)]
X=[2*(i%4)+i//4%2 for i in range(32)]
Y=[i//4 for i in range(32)]
I={chr(97+x)+str(y+1):i for i,(x,y) in enumerate(zip(X,Y))}
D=((1,-1),(1,1),(-1,-1),(-1,1))
P=(15<<28,15)
F=2**32-1
C=int.bit_count
Z=0x6666660
S=[]
J=[]
for x,y in zip(X,Y):
 s=[]
 j=[]
 for r,f in D:
  u,v=x+f,y+r
  s.append(B[4*v+u//2] if 0<=u<8 and 0<=v<8 else 0)
  u,v=u+f,v+r
  j.append((s[-1],B[4*v+u//2]) if 0<=u<8 and 0<=v<8 else (0,0))
 S.append(s)
 J.append((j[:2],j[2:],j))

def bits(a):
 while a:
  x=a&-a
  yield x
  a^=x

def near(a):
 return (a>>4&0xf0f0f0f0|a>>3&0xe0e0e0e,a>>4&0x0f0f0f0f|a>>5&0x70707070,
 a<<4&0xf0f0f0f0|a<<5&0xe0e0e0e,a<<4&0x0f0f0f0f|a<<3&0x70707070)

def jump(ms,x,y,b,e,t,p,c):
 n=len(ms)
 if not y&p:
  for v,z in J[y.bit_length()-1][t]:
   if v&b and z&e:jump(ms,x,z,b^v,e|v,t,p,c|v)
 if c and n==len(ms):ms.append((x,y,c))

def moves(a,b,k,t,e,n,d):
 h=a&k
 u,v=(h,a) if t else (a,h)
 l,r,s,z=near(b)
 j=(l&e>>7&0xeeeeeeee|r&e>>9&0x77777777)&(a if wide else u)|(s&e<<9&0xeeeeeeee|z&e<<7&0x77777777)&(a if wide else v)
 ms=[]
 if j:
  for x in bits(j):jump(ms,x,x,b,e|x,2 if wide or x&k else t,0 if x&k else P[t],0)
 else:
  masks=n[0]&u,n[1]&u,n[2]&v,n[3]&v
  if not d:return masks
  for i,m in enumerate(masks):
   for x in bits(m):ms.append((x,S[x.bit_length()-1][i],0))
 return ms

def value(a,k,t):
 m=a^k
 r=C(m&0xf0f0f0f0)+2*C(m&0xff00ff00)+4*C(m&0xffff0000)
 return 100*C(a)+112*C(k)+9*C(m&Z)+13*C(k&Z)+7*C(m&P[t^1]&0x60000006)+3*(7*C(m)-r if t else r)

wide=False
CAP=9000
def search(a,b,k,t,q,p,d,lo,hi,ms=None):
 global left
 if not left:raise StopIteration
 left-=1
 if q==40:return 0
 key=a,b,k,t,q,p
 h=tab.get(key)
 if h and h[0]>=d and (not h[2] or h[2]>0 and h[1]>=hi or h[2]<0 and h[1]<=lo):return h[1]
 e=F^(a|b)
 n=near(e)
 if ms is None:ms=moves(a,b,k,t,e,n,d)
 if type(ms)==tuple:
  u,v,w,x=ms
  if not (u|v|w|x):return p-20000
  if p==limit:return 0
  l,r,s,z=n
  h=b&k
  e=(l|r)&(b if t else h)|(s|z)&(h if t else b)
  v=value(a,a&k,t)-value(b,h,t^1)+3*(C(u|v|w|x)-C(e))
  if k and C(a|b)<7 and abs(v)>50:
   x,y=(a,b) if v>0 else (b,a)
   y=y.bit_length()-1
   v+=(1 if v>0 else -1)*(35-5*min(max(abs(X[i.bit_length()-1]-X[y]),abs(Y[i.bit_length()-1]-Y[y])) for i in bits(x)))
  return v
 if not ms:return p-20000
 if p==limit:return 0
 hint=h[3] if h else None
 if len(ms)>1:ms.sort(key=lambda m:(m==hint,H.get(m,0)+16*C(m[2])+9*bool(m[1]&P[t] and not m[0]&k)+C(m[1]&Z)-C(m[0]&Z)),reverse=True)
 best=-30000
 orig=lo
 for m in ms:
  x,y,c=m
  kk=k&~(x|c)
  if x&k or y&P[t]:kk|=y
  v=-search(b^c,(a^x)|y,kk,t^1,0 if c else q+1,p+1,max(0,d-1),-hi,-lo)
  if v>best:best,pick=v,m
  if v>lo:lo=v
  if lo>=hi:
   H[m]=H.get(m,0)+d*d
   break
 tab[key]=d,best,(best>=hi)-(best<=orig),pick
 return best

def choose(g):
 global left,tab,limit,wide,H
 s,t,q=g['position'].split()
 a,b,k=[sum(x for x,c in zip(B,s) if c in w) for w in ('bB','wW','BW')]
 t=int(t=='w')
 if t:a,b=b,a
 legal={}
 for m in g['legal_moves']:
  path=[I[m[i:i+2]] for i in range(0,len(m),2)]
  c=sum(B[(i+j+bool(i&4))//2] for i,j in zip(path,path[1:]) if abs(i-j)>5)
  legal[B[path[0]],B[path[-1]],c]=m
 if not wide:
  e=F^(a|b)
  wide=set(moves(a,b,k,t,e,near(e),1))!=legal.keys()
 pick=next(iter(legal))
 if len(legal)>1:
  tab={}
  H={}
  left=CAP
  p=g.get('plies',0)
  limit=g.get('max_plies',400)
  q=int(q)
  for d in range(1,40):
   try:v=search(a,b,k,t,q,p,d,-30000,30000,list(legal))
   except StopIteration:break
   pick=tab[a,b,k,t,q,p][3]
   if abs(v)>19000:break
 return legal[pick]

if __name__=='__main__':
 conn=HTTPConnection(urlsplit(environ['MAKEFUN_ENV_URL']).netloc)
 def post(path,body):
  conn.request('POST',path,dumps(body),{'Content-Type':'application/json'})
  r=conn.getresponse()
  if r.status!=200:raise RuntimeError(r.read())
  return load(r)
 while True:
  g=post('/game',{})
  if g['status']=='done':break
  wide=False
  while g['status']=='your_move':g=post('/move',dict(game=g['game'],move=choose(g)))
