# Independent plain-Python check (no numba, no shared code) of the explicit pair printed by warmup_example.py; replies built state by state.
import sys; from fractions import Fraction as F
sys.setrecursionlimit(10000)
def best(Mo,Mt,start,k,U):
    top=[None]
    def go(o,t,used,a,q,seen,pay):
        if (a,q) in seen:
            c=pay[seen[a,q]:]; v=F(sum(c),len(c)); top[0]=v if top[0] is None else max(top[0],v); return
        for x in ((o[a],) if a in o else (0,1)):
            o2={**o,a:x}; y=Mo[q]; s2={**seen,(a,q):len(pay)}; p2=pay+[U[x][y]]; q2=Mt[q][x]
            if (a,y) in t: go(o2,t,used,t[a,y],q2,s2,p2)
            else:
                for b in range(min(used+1,k)): go(o2,{**t,(a,y):b},max(used,b+1),b,q2,s2,p2)
    go({}, {}, 1, 0, start, {}, []); return top[0]
if __name__=='__main__':
    import ast
    M1,M2,U,s0,kmax=ast.literal_eval(sys.argv[1])
    for name,M in (('replies to M2',M2),('replies to M1',M1)): print(name,[str(best(M[0],M[1],s0,k,U)) for k in range(1,kmax+1)])
