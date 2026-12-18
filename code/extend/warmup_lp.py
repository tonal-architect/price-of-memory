# For each surviving pair: does the play from (e1,e2) reach the cycle, and do payoffs T>R>P>S, 2R>T+S exist for which both earn the best possible average?
import sys, itertools, time
import numpy as np
from warmup import side
from scipy.optimize import linprog
def build(c,w,z,u):
    Mo=[1-x for x in w]+[z]; Mt=[[0,0] for _ in range(c+1)]
    for i in range(c): Mt[i][w[i]]=(i+1)%c; Mt[i][1-w[i]]=u%(c+1); u//=c+1
    Mt[c][z]=u%(c+1); u//=c+1; Mt[c][1-z]=u; return Mo,Mt
def means(Mo,Mt,c):                # cycle means as (T,R,P,S) frequency vectors, from the start-up state, every stationary policy
    out=set()
    for pol in itertools.product((0,1),repeat=c+1):
        seen={}; h=[]; q=c
        while q not in seen:
            seen[q]=len(h); a=pol[q]; h.append({(1,0):0,(0,0):1,(1,1):2,(0,1):3}[a,Mo[q]]); q=Mt[q][a]
        cyc=h[seen[q]:]; out.add(tuple(cyc.count(i)/len(cyc) for i in range(4)))
    return out
if __name__ == '__main__':
    tot=feas=0
    for c in map(int,sys.argv[1].split(',')):
        for w in itertools.product((0,1),repeat=c):
            if sum(w) in (0,c) or w!=min(w[i:]+w[:i] for i in range(c)) or any(c%d==0 and w==w[:d]*(c//d) for d in range(1,c)): continue
            wb=tuple(1-x for x in w); A=[build(c,w,0,int(u)) for u in side(c,np.array(w,np.int64),0)]; B=[build(c,wb,1,int(u)) for u in side(c,np.array(wb,np.int64),1)]
            v1=np.array([sum(w),0,0,c-sum(w)])/c; v2=np.array([c-sum(w),0,0,sum(w)])/c; loops=sum(M[1][c][0]==c for M in A),sum(M[1][c][1]==c for M in B)
            def cone(v,M): return frozenset(tuple(np.round(np.array(x)-v,9)) for x in means(*M,c))
            # group machines by (constraints, behaviour needed in the joint play); keep it simple: first single-machine feasibility
            base=[[-1,1,0,0],[0,-1,1,0],[0,0,-1,1],[1,-2,0,1]]
            def lp(rows):
                # variables T,R,P,S,eps with R=1,P=0; base rows <= -eps, rows <= 0
                Aub=[list(b)+[1] for b in base]+[list(r)+[0] for r in rows]; r=linprog([0,0,0,0,-1],A_ub=Aub,b_ub=[0]*len(Aub),A_eq=[[0,1,0,0,0],[0,0,1,0,0]],b_eq=[1,0],bounds=[(None,None)]*4+[(None,1)])
                return (r.status==0 and r.x[4]>1e-7), r
            cache={}
            def ok(rows):
                if rows not in cache: cache[rows]=lp(rows)[0]
                return cache[rows]
            A=[(M,cone(v1,M)) for M in A]; B=[(M,cone(v2,M)) for M in B]; A2=[x for x in A if ok(x[1])]; B2=[x for x in B if ok(x[1])]; pairs=f=0; ex=None
            for (M2,ca) in A2:
                for (M1,cb) in B2:
                    s=q=c; hist={}
                    while (s,q) not in hist: hist[s,q]=1; s,q=M1[1][s][M2[0][q]],M2[1][q][M1[0][s]]
                    if not(s<c and s==q): continue
                    pairs+=1
                    if ok(ca|cb): f+=1; ex=ex or (M1,M2,[round(float(x),4) for x in lp(ca|cb)[1].x])
            tot+=pairs; feas+=f
            print('c',c,'word of player 1',''.join('CD'[x] for x in w),'| survivors',len(A),len(B),'self-loops',loops,'| payoff-feasible',len(A2),len(B2),'| pairs reaching the cycle',pairs,'| feasible for some payoffs',f,ex or '',flush=True)
    print('TOTAL pairs',tot,'feasible',feas)
