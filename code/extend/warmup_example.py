# Exact verification of a turn-taking equilibrium that needs a start-up state: six states, cycle length five.
import numpy as np, itertools
from fractions import Fraction as F
from sizes import reply
from warmup import side
from warmup_lp import build
T,R,P,S=14,7,0,-1; U=np.array([[R,S],[T,P]],np.int64); c=5; w=(0,0,1,1,1); wb=tuple(1-x for x in w)
def info(M,s=5):
    Mo=np.array(M[0],np.int64); Mt=np.array(M[1],np.int64); b=[reply(6,k,Mo,Mt,s,U) for k in range(1,7)]
    return b,min((b[5]-b[k-1])/(6-k) for k in range(1,6))
A=[build(c,w,0,int(u)) for u in side(c,np.array(w,np.int64),0)]; B=[build(c,wb,1,int(u)) for u in side(c,np.array(wb,np.int64),1)]
def best(L,v):
    r=[]
    for M in L:
        mo=np.array(M[0]);
        if reply(6,1,np.array(M[0],np.int64),np.array(M[1],np.int64),5,U)>=v: continue
        b,cap=info(M)
        if b[5]==v and cap>0: r.append((cap,M,[str(x) for x in b]))
    return sorted(r,key=lambda x:-x[0])
a=best(A,F(3*T+2*S,5)); print('opponents of the player with word CCDDD (facing start-up C):',len(a),a[:2])
b=best(B,F(2*T+3*S,5)); print('the other side:',len(b),b[:2])
def play(M1,M2,n=16):
    s=q=5; tr=[]; last=None
    for t in range(60):
        tr.append('CD'[M1[0][s]]+'CD'[M2[0][q]]); s,q=M1[1][s][M2[0][q]],M2[1][q][M1[0][s]]
    return tr,(s==q and s<5)
ok=[(min(x[0],y[0]),-i-j,y[1],x[1],x[2],y[2]) for i,x in enumerate(a) for j,y in enumerate(b) if play(y[1],x[1])[1]]
ok.sort(key=lambda z:(-z[0],-z[1])); print('pairs that reach the cycle',len(ok)); c0,_,M1,M2,ba,bb=ok[0]
print('M1',M1); print('M2',M2); print('best replies to M2',ba,'to M1',bb); print('play',play(M1,M2)[0][:16]); print('equilibrium for every equal cost up to',c0)
import subprocess,sys
from pathlib import Path
verifier = Path(__file__).resolve().with_name('warmup_verify.py')
check = subprocess.run([sys.executable,str(verifier),repr((M1,M2,[[R,S],[T,P]],5,6))],
                       check=True,stdout=subprocess.PIPE,text=True)
print(check.stdout,end='')
assert check.stdout.splitlines() == ['replies to M2 '+str(ba), 'replies to M1 '+str(bb)]
assert c0 == F(1,7)
