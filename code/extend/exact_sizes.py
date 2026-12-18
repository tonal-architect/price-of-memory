"""Verify the published Lambda(n) table by testing both sides of each proposed value.
Python, numpy and numba. n=2,...,6 and two small integer games. No floating point.
"""
import itertools as it
from fractions import Fraction as F
import numpy as np
from numba import njit
@njit
def dfs(t,op,score,out,tr,seen,q,r,used,k,time,total,strict):
    if seen[q,r]!=-1:
        d=total-seen[q,r]
        return d>=0 if strict else d>0
    seen[q,r]=total
    y=op[r]
    a=out[q];b=tr[q,y]
    found=False
    for x in range(2):
        if a>=0 and a!=x:continue
        out[q]=x
        for z in range(min(used+1,k)):
            if b>=0 and b!=z:continue
            tr[q,y]=z
            if dfs(t,op,score,out,tr,seen,z,t[r,x],max(used,z+1),k,time+1,total+score[x,y],strict):
                found=True;break
        if found:break
    out[q]=a;tr[q,y]=b;seen[q,r]=-1
    return found
# sentinel -1 must differ from every possible cumulative score; all scores are even.
@njit
def feasible(t,op,U,total,num,den,strict):
    n=len(op)
    seen=np.full((n,n),-1,np.int64)
    tr=np.full((n,2),-1,np.int64)
    out=np.full(n,-1,np.int64)
    for k in range(1,n):
        score=2*((n*U-total)*den+n*(n-k)*num)
        for r in range(n):
            if dfs(t,op,score,out,tr,seen,0,r,1,k,0,0,strict):
                return False
    return True
def side(w,pay,bound,strict):
    T,R,P,S=pay;n=len(w)
    U=np.array([[R,S],[T,P]],np.int64)
    op=1-np.array(w,np.int64)
    rewards=[T if x else S for x in w]
    total=sum(rewards)
    # The prescribed n-cycle has sum of centred rewards zero. Its edge
    # increments determine a potential. Any violating alternative edge,
    # followed by prescribed edges back to its origin, strictly beats it.
    h=[0]
    for a in rewards:h.append(h[-1]+a*n-total)
    assert h.pop()==0
    possible=[[j for j in range(n) if h[j]-h[i]>=n*(R if w[i] else P)-total] for i in range(n)]
    t=np.empty((n,2),np.int64)
    for i,x in enumerate(w):t[i,x]=(i+1)%n
    for alt in it.product(*possible):
        for i,x in enumerate(w):t[i,1-x]=alt[i]
        if feasible(t,op,U,total,bound.numerator,bound.denominator,strict):return alt
    return None
def check(n,pay,bound):
    T,R,P,S=pay
    witness=None;count=0
    for w in it.product([0,1],repeat=n):
        v=tuple(1-x for x in w)
        if min(sum(T if x else S for x in s) for s in (w,v))<=P*n:continue
        if any(w==w[j:]+w[:j] for j in range(1,n)):continue # a short blind repetition saves states
        if w!=min(s[j:]+s[:j] for s in (w,v) for j in range(n)):continue
        count+=1
        if side(w,pay,bound,True) and side(v,pay,bound,True):raise AssertionError(('higher',w,pay))
        if witness is None:
            a=side(w,pay,bound,False)
            if a:
                b=side(v,pay,bound,False)
                if b:witness=w,a,b
    assert witness,(pay,n,bound)
    print(pay,n,bound,'classes',count,'witness',witness,flush=True)
if __name__=='__main__':
 for n in range(2,7):
    for pay,row in [((5,3,1,0),['1','1/3','3/10','1/6','2/15']),((10,9,1,0),['1/2','1/6','1/4','1/5','1/6'])]:
        check(n,pay,F(row[n-2]))
