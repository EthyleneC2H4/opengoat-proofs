from itertools import combinations
from collections import Counter
from math import comb
def enum(n=7,p=1):
 allm=2**n-1;common=(2**(n-p)-1)
 def ok(x,y):return bool(x&~y) and (bool(x&~y&~common) or (x&~y).bit_count()>=2)
 def f(L,D,u=0):
  if len(L)==5:
   if u==allm:yield tuple(L)
   return
  for i,x in enumerate(D):
   if len(D)-i<5-len(L):return
   yield from f(L+[x],[y for y in D[i+1:] if ok(x,y) and ok(y,x)],u|x)
 yield from f([],list(range(1,allm)))
