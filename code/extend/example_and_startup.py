# (1) Independent plain-Python check of the concave-bill example. (2) Do opposite-diagonal equilibria with start-up states exist (n<=4)?  (3) inequalities used in the proof.
import sys, os, random, itertools
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from fractions import Fraction as F
T,R,P,S = 5,3,1,0; U = [[R,S],[T,P]]
M1 = ((0,1,0,1), ((1,2),(3,1),(1,1),(0,1))); M2 = ((1,1,0,0), ((1,0),(2,0),(0,3),(0,0)))
def avg(A,a,B,b):
    seen, pay = {}, []
    while (a,b) not in seen:
        seen[a,b] = len(pay); x, y = A[0][a], B[0][b]; pay.append(U[x][y]); a, b = A[1][a][y], B[1][b][x]
    c = pay[seen[a,b]:]; return F(sum(c), len(c))
f = [None, F(0), F(12,10), F(13,10), F(14,10)]; s = r = 0
for t in range(4):
    for A,a,B,b,who in ((M1,s,M2,r,1),(M2,r,M1,s,2)):
        v = avg(A,a,B,b); best = {}
        for k in (1,2,3,4):
            best[k] = max(avg((o, tuple(zip(tr[::2], tr[1::2]))), 0, B, b) for o in itertools.product((0,1),repeat=k) for tr in itertools.product(range(k),repeat=2*k)) if k < 4 else None
        polys = max(avg((tuple(p), tuple((B[1][q][p[q]],)*2 for q in range(4))), b, B, b) for p in itertools.product((0,1),repeat=4))
        print('period', t+1, 'player', who, 'payoff', v, 'best possible', polys, 'best by size', {k: str(x) for k,x in best.items() if x is not None}, 'equilibrium', polys == v and all(v - f[4] >= best[k] - f[k] for k in (1,2,3)))
    x, y = M1[0][s], M2[0][r]; print('   actions', 'CD'[x], 'CD'[y]); s, r = M1[1][s][y], M2[1][r][x]
rnd = random.Random(1); bad = 0
for _ in range(200000):
    A, B = F(rnd.randint(1,60)), F(rnd.randint(1,60)); s = -F(rnd.randint(0,int(A*10)),10); mx = max(A-B,B)/2
    if A+B+s <= 0: continue
    if s == 0: continue
    for n in range(3,9):
        for c in range(2,n+1):
            for k in range(1,c):
                if k*(A+B)+(c-k)*s <= 0: continue          # the other player gets T k times and must beat P
                b = ((c-k)*(A+B)+k*s)/c/(n-1)
                if (n,c) == (3,2): continue
                if k == 1 and n <= 5 and (n,c) not in ((3,2),(4,2),(5,2),(5,3)):
                    if n == 3: continue
                    b = min(b, ((c-1)*B/c + (c-2)*(A-s)/(2*c))/(n-1))
                bad += b > mx
print('inequality failures', bad)
