"""Check Section 9 with exact integers. No floating point or random primes."""
from math import gcd, prod
from random import Random
from sympy import primerange

rng = Random(478)
trials = 0
for n in (12, 23, 52, 128):
    K = 2**n
    primes = list(primerange(2, 20000))[:n+1]
    P = prod(primes)
    assert P > K
    L = 1 << (4*(sum(primes)+len(primes))).bit_length()
    if L > K:
        # Include the small example with a smaller grouping factor.
        L = 16
    assert K % L == 0
    for e in [0, 1, K-1] + [rng.randrange(K) for _ in range(100)]:
        a = e*P//K
        c = [a*pow(P//p, -1, p)%p for p in primes]
        c0,rem = divmod(a-sum(v*(P//p) for v,p in zip(c,primes)), P)
        assert rem == 0 and -len(c) <= c0 <= 0
        total = c0*K+sum(v*(K//p) for v,p in zip(c,primes))
        assert 0 <= e-total <= 1+sum(primes)
        b = [L*(K//(L*p)) for p in primes]
        d = e-c0*K-sum(v*w for v,w in zip(c,b))
        assert 0 <= d <= 1+sum(primes)*(1+L)
        trials += 1
print(trials, "exponent recoveries")

# Small exact replay, using a shorter address for S while keeping the inequalities.
K,L=128,16
S=2**512
T=S**K
indices=[1,2,3,5]
D={p:S**(L*p)-2**L for p in indices}
M=prod(D.values())
Y=Z=0
changes=[]
for p in indices:
    b=L*(K//(L*p))
    r=K%(L*p)
    xp=[rng.randrange(S//2**b) for _ in range(3)]
    zp=[a*2**b for a in xp]
    Xp,Zp=[sum(v*S**(2*j) for j,v in enumerate(row)) for row in (xp,zp)]
    Mp=M//D[p]
    loss=gcd(D[p],Mp*S**r)
    assert 1 < loss <= 2**(L*(1+sum(max(p,q) for q in indices if q!=p))) < S
    assert Zp==Xp*2**b < S**(L//2) < D[p]//loss
    Y+=Mp*Xp
    Z+=Mp*S**r*Zp
    changes.extend(Mp*S**(r+2*j) for j in range(len(xp)))
V,rem=divmod(T*Y-Z,M)
assert V>=0 and rem==0
assert all(delta%M for delta in changes)
assert all((a-b)%M for i,a in enumerate(changes) for b in changes[:i])
print("Packed quotient verified,",len(changes),"single and",
      len(changes)*(len(changes)-1)//2,"paired errors rejected")
