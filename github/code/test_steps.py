# Tests the STEPS of the proof on random machines of 2..12 states, beyond the reach of exhaustive search (exact fractions, real play).
# Step A (every-period claim, opposite diagonal): the smaller machine built in the proof really has < n states and really earns >= v - (T-R)/2.
# Step B (same construction, main diagonal): one extra betrayal gives a loop that beats v, so such a pair is never stable in every period.
# Step C (start-only claim, main diagonal): always betraying earns at least P + (T-P)/n.
# Step D (closed form): in the range 2P <= R+S the answer max(lambda_2, lambda_alt) equals max(R-P-(T-R), T-R)/2, and lambda_2 <= lambda_alt iff R-P <= 2(T-R).
import random
from fractions import Fraction as F
rnd = random.Random(7)
def pay(): 
    while True:
        S, P, R, T = sorted(rnd.sample(range(60), 4))
        if 2 * R > T + S: return {'CC': R, 'CD': S, 'DC': T, 'DD': P}, T, R, P, S
def average(machine, q, opp, p, U):           # machine: list of (action, {C: next, D: next}); returns the long-run average of the first player
    seen = {}; hist = []
    while (q, p) not in seen:
        seen[q, p] = len(hist); a, b = machine[q][0], opp[p][0]; hist.append(U[a + b]); q, p = machine[q][1][b], opp[p][1][a]
    h = hist[seen[q, p]:]; return F(sum(h), len(h))
flip = {'C': 'D', 'D': 'C'}
def build(n, diagonal, U, v, r, opp):         # the proof's construction; returns (machine, start, opponent start, loop length) 
    h = [F(0)]
    for x in r[:-1]: h.append(h[-1] + v - x)
    j = min(range(n), key=lambda i: (h[(i + 1) % n], rnd.random())); other = flip[act[j]]; m = opp[j][1][other]; L = (j - m) % n + 1
    if L < n or diagonal == 'main':
        M = [(other if (m + i) % n == j else act[(m + i) % n], {'C': (i + 1) % L, 'D': (i + 1) % L}) for i in range(L)]; return M, 0, m, L, j
    M = []; order = [(j + 2 + i) % n for i in range(n - 2)]     # the states kept, then the merged state: cooperate, stay after C, go on after D
    for i, q in enumerate(order): M.append((act[q], {'C': i + 1, 'D': i + 1}))
    M.append(('C', {'C': n - 2, 'D': 0})); return M, n - 2, j, L, j
counts = dict(A=0, A_full=0, A_one=0, B=0, C=0, D=0)
for _ in range(300000):
    U, T, R, P, S = pay(); n = rnd.randint(2, 12); kind = rnd.choice(['main', 'opp']); act = [rnd.choice('CD') for _ in range(n)]
    if len(set(act)) == 1: continue
    po = [a if kind == 'main' else flip[a] for a in act]; r = [U[a + b] for a, b in zip(act, po)]; v = F(sum(r), n)
    opp = [(po[i], {act[i]: (i + 1) % n, flip[act[i]]: (i + 1) % n if rnd.random() < .5 else rnd.randrange(n)}) for i in range(n)]
    if kind == 'opp':
        if v >= R: continue                   # the proof picks the player who earns less than R
        M, q, p, L, j = build(n, kind, U, v, r, opp); w = average(M, q, opp, p, U); assert act[j] == 'D'
        if L == 1: assert w == R > v; counts['A_one'] += 1; continue
        assert len(M) < n and w >= v - F(T - R, L) and w >= v - F(T - R, 2); counts['A'] += 1; counts['A_full'] += L == n
    else:
        M, q, p, L, j = build(n, kind, U, v, r, opp); w = average(M, q, opp, p, U); assert act[j] == 'C' and len(M) <= n and w > v; counts['B'] += 1
        k = rnd.randint(0, 4)                 # add k start-up states, still on the main diagonal, off-path moves at random
        N = n + k; full = list(opp) + [None] * k
        for i in range(k):
            a = rnd.choice('CD'); nxt = n + i + 1 if i + 1 < k else rnd.randrange(n); full[n + i] = (a, {a: nxt, flip[a]: rnd.randrange(N)})
        assert average([('D', {'C': 0, 'D': 0})], 0, full, n if k else 0, U) >= P + F(T - P, N); counts['C'] += 1
    A, B = R - P, T - R; l2 = max(F(x * A - B, x * (x + 1)) for x in range(1, 130)); alt = min(F(B, 2), F(T + S, 2) - P)
    if 2 * P <= R + S: assert max(l2, alt) == F(max(A - B, B), 2) and (l2 <= alt) == (A <= 2 * B); counts['D'] += 1
print('all assertions held:', counts)
