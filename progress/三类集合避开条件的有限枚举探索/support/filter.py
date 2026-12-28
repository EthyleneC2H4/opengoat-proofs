from explore import *
import itertools as it
import json
def fresh(a,b):
 return all(not any((x&~y)&~z==0 for z in b) for x in a for y in a if x!=y)
def classdata(q):
 # coords Y-local: A=0..3-q, P=4..5, triple=4-q..3, personal6. Z-local: B=4..7-q replaced, P=4..5, etc
 m=4-q
 P=[8,9]
 A=list(range(m));C=list(range(m,4));B=list(range(4,4+m));D=list(range(4+m,8))
 def remap(t,g):
  return tuple(sorted(sum(1<<g[i]for i in range(7) if x>>i&1)for x in t))
 valid=[t for t in enum(7,1) if all(x&112 and x&((1<<m)-1|64) for x in t)]
 sy=[list(a)+list(b)+list(c)+[6] for a in it.permutations(range(m)) for b in it.permutations(range(m,4))for c in it.permutations([4,5])]
 zsy=[a for a in sy if a[m:]==list(range(m,7))]
 def reduce(ts,H):
  avail=set(ts)
  while avail:
   t=min(avail);yield t
   for h in H:avail.discard(remap(t,h))
 Y=[remap(t,A+C+P+[10])for t in reduce(valid,sy)]
 Z=[remap(t,B+C+P+[11])for t in reduce(valid,zsy)]
 X=[x for x in range(1,256)if x&(15<<4) and x&(sum(1<<y for y in A+D))]
 print('counts',q,len(valid),len(Y),len(Z),len(X),flush=True)
 return Y,Z,X
if __name__=='__main__':
 for q in range(3):
  Y,Z,X=classdata(q)
  with open(f'cla{q}.txt','w')as f:
   print(len(Y),len(Z),len(X),file=f)
   for t in Y+Z:print(*t,file=f)
   print(*X,file=f)
