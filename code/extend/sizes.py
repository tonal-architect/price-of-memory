"""Largest equal per-state price for a nontrivial semi-perfect equilibrium.
Use the opposite-cycle reduction in Appendix C. All means are ratios.
Supported range: 2..6 states, integer payoffs with absolute value <= 10^6.
"""
import itertools
import sys
from fractions import Fraction as F

import numba as nb
import numpy as np


@nb.njit("UniTuple(i8,2)(i8,i8[:],i8[:,:],i8[:],i8[:,:],i8,i8,i8,i8[:,:],i8[:],i8,i8[:,:])")
def _search(k, op, trans, out, step, used, a, q, seen, sums, t, U):
    # Branch only on a new output or a new transition encountered in play.
    # For n,k <= 6, |cycle sum| <= 36*10^6, denominator <= 36.
    start = seen[a,q]
    if start >= 0:
        return sums[t] - sums[start], t - start
    seen[a,q] = t
    y = op[q]
    old_x, old_b = out[a], step[a,y]
    num, den = 0, 0  # denominator zero means no branch has been visited yet
    for x in range(2):
        if old_x >= 0 and old_x != x:
            continue
        out[a] = x
        sums[t+1] = sums[t] + U[x,y]
        for b in range(min(used+1, k)):
            if old_b >= 0 and old_b != b:
                continue
            step[a,y] = b
            p, d = _search(k, op, trans, out, step, max(used,b+1), b,
                           trans[q,x], seen, sums, t+1, U)
            if den == 0 or p*den > num*d:
                num, den = p, d
    seen[a,q] = -1
    out[a], step[a,y] = old_x, old_b
    return num, den


def reply(n, k, op, trans, phase, U):
    """Best gross payoff against the opponent from phase, with at most k states."""
    if not (1 <= k <= n <= 6 and 0 <= phase < n):
        raise ValueError("unsupported number of states or phase")
    if U.dtype != np.int64 or U.min() < -10**6 or U.max() > 10**6:
        raise ValueError("use bounded int64 payoffs")
    p, d = _search(k, op, trans, np.full(k,-1,np.int64), np.full((k,2),-1,np.int64),
                   1, 0, phase, np.full((k,n),-1,np.int64),
                   np.zeros(n*k+1,np.int64), 0, U)
    return F(p,d)


def best_side(word, U, floor):
    n = len(word)
    op = 1 - np.array(word, np.int64)
    rewards = [int(U[x,op[i]]) for i,x in enumerate(word)]
    V = sum(rewards)
    v = F(V,n)
    # A free edge followed by prescribed edges back to its source cannot
    # beat the prescribed mean. These tests suffice by telescoping.
    h = [0]
    for u in rewards:
        h.append(h[-1] + n*u - V)
    assert h.pop() == 0
    choices = [[j for j in range(n) if h[j]-h[i] >= n*int(U[1-x,op[i]])-V]
               for i,x in enumerate(word)]
    trans = np.empty((n,2),np.int64)
    for i,x in enumerate(word):
        trans[i,x] = (i+1)%n
    witness = None
    for free in itertools.product(*choices):
        for i,x in enumerate(word):
            trans[i,1-x] = free[i]
        cap = None
        for k in range(1,n):
            for phase in range(n):
                cost = (v-reply(n,k,op,trans,phase,U))/(n-k)
                cap = cost if cap is None else min(cap,cost)
                if cap <= floor:
                    break
            if cap <= floor:
                break
        if cap > floor:
            floor, witness = cap, free
    return floor,witness


def size_value(n, pay):
    if not 2 <= n <= 6 or any(type(v) is not int or abs(v)>10**6 for v in pay):
        raise ValueError("expected 2..6 states and bounded integer payoffs")
    T,R,P,S = pay
    if not (T>R>P>S and 2*R>T+S):
        raise ValueError("outside payoff assumptions")
    U = np.array([[R,S],[T,P]],np.int64)
    best, arg = F(0),None
    for w in itertools.product((0,1),repeat=n):
        v = tuple(1-x for x in w)
        if min(sum(T if x else S for x in s) for s in (w,v)) <= n*P:
            continue
        if any(w == w[i:]+w[:i] for i in range(1,n)):
            continue
        if w != min(s[i:]+s[:i] for s in (w,v) for i in range(n)):
            continue
        a, left = best_side(w,U,best)
        if left is None:
            continue
        b, right = best_side(v,U,best)
        if right is not None:
            best, arg = min(a,b), (w,left,right)
    return best,arg


if __name__ == '__main__':
    ns = [int(x) for x in sys.argv[1].split(',')] if len(sys.argv)>1 else list(range(2,7))
    for pay, row in [((5,3,1,0),('1','1/3','3/10','1/6','2/15')),
                     ((10,9,1,0),('1/2','1/6','1/4','1/5','1/6'))]:
        for n in ns:
            value,witness = size_value(n,pay)
            print(pay,n,value,witness,flush=True)
            assert value == F(row[n-2])

