#!/usr/bin/env python3
"""Checks of the QuarticGauss statements on the actual Gauss sums.

For every prime p = 5 mod 8 below the bound: the quartic character chi mod p with chi(2) = i, the
Jacobi sum J = J(chi, chi) = a + bi, and the Gauss sums g~_4(nu, c) over Z[i] at c = J and conj(J),
all from their definitions. Checks: J is primary with a = 3 mod 4, b = 6 mod 8; the dictionary
g~_4(J) = conj(chi(2a)) tau(chi)/sqrt p; chi(a) = -i^((a^2-1)/4) = i^(Q+1), with the value by a mod 8;
i^Q = i eta(p); (2/J)_4 = i^(ab/2); the hypotheses of reduce_first and reduce_second one by one
(twist rule at -i, m^3, 8, -1 with the symbol values, conjugation rule); and both class-sum
identities (the paper's Theorem A), for m in {1, 3, 5, 7} and n in {-1, 0, 1, 2}. Floating point to 1e-9.

Usage: python3 numerics/quarticgauss_check.py [bound]
"""

import cmath
import math
import sys

BOUND = int(sys.argv[1]) if len(sys.argv) > 1 else 1200
I = 1j

def is_prime(m):
    return m > 1 and all(m % k for k in range(2, int(m ** 0.5) + 1))

def e(x):
    return cmath.exp(2j * math.pi * x)

def prim_root(p):
    fac = [q for q in range(2, p) if (p - 1) % q == 0 and is_prime(q)]
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in fac):
            return g

def pinned_chi(p):
    """chi with chi(2) = i, as a dict on 1..p-1."""
    g = prim_root(p)
    log = {}
    x = 1
    for k in range(p - 1):
        log[x] = k
        x = x * g % p
    for zeta in (I, -I):  # chi(g) = zeta
        chi = {x: zeta ** (log[x] % 4) for x in range(1, p)}
        if abs(chi[2] - I) < 1e-12:
            chi[0] = 0
            return chi

def mul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])

def symbol(d, c, p):
    """(d/c)_4 for a split primary prime c = (a, b) of norm p; d = (x, y) in Z[i]."""
    a, b = c
    r = (-a * pow(b, -1, p)) % p          # image of i modulo c
    dm = (d[0] + d[1] * r) % p
    if dm == 0:
        return 0
    t = pow(dm, (p - 1) // 4, p)
    vals = {1: 1, r: I, p - 1: -1, (-r) % p: -I}
    return vals[t]

def gt(nu, c, p):
    """g~_4(nu, c) = N(c)^(-1/2) sum_{d mod c} (d/c)_4 e~(nu d / c), d over 0..p-1."""
    s = 0
    for d in range(p):
        sym = symbol((d, 0), c, p)
        if sym == 0:
            continue
        z = mul(mul(nu, (d, 0)), (c[0], -c[1]))     # nu d conj(c); nu d / c = z / p
        s += sym * e(2 * z[0] / p)
    return s / math.sqrt(p)

count = 0
for p in range(13, BOUND):
    if not (is_prime(p) and p % 8 == 5):
        continue
    chi = pinned_chi(p)
    J = sum(chi[x] * chi[(1 - x) % p] for x in range(p))
    a, b = round(J.real), round(J.imag)
    assert abs(J - (a + b * I)) < 1e-9 and a * a + b * b == p
    assert a % 4 == 3 and b % 8 == 6                       # Jacobi sum is the primary prime
    c, cb = (a, b), (a, -b)
    # chi is the residue symbol at c on rational integers
    assert all(abs(symbol((x, 0), c, p) - chi[x]) < 1e-12 for x in range(1, p))
    tau = sum(chi[x] * e(x / p) for x in range(1, p)) / math.sqrt(p)
    g1 = gt((1, 0), c, p)
    assert abs(g1 - chi[(2 * a) % p].conjugate() * tau) < 1e-9          # dictionary
    assert abs(tau - I * chi[a % p] * g1) < 1e-9                         # pinned form
    Q = (p - 1) // 4
    assert Q % 2 == 1
    ca = -(I ** (((a * a - 1) // 4) % 4))
    assert abs(chi[a % p] - ca) < 1e-12 and abs(ca - I ** ((Q + 1) % 4)) < 1e-12
    assert abs(ca - (1 if a % 8 == 3 else -1)) < 1e-12
    eta = (-1) ** ((p - 5) // 8)
    assert abs(I ** (Q % 4) - I * eta) < 1e-12
    assert abs(symbol((2, 0), c, p) - I ** (((a * b) // 2) % 4)) < 1e-12     # (2/pi)_4 = i^(ab/2)
    u = (a + b * I) / math.sqrt(p)                                        # J / |J|
    k = (Q - 1) // 2
    gmi = gt((0, -1), c, p)
    assert abs(tau - I * I ** ((Q + 1) % 4) * g1) < 1e-9                  # hdict
    assert abs(gmi - ((-1) ** Q * I ** (Q % 4)).conjugate() * g1) < 1e-9  # twist at -i
    assert abs(((-1) ** Q * I ** (Q % 4)).conjugate() - (-1) ** k * I) < 1e-12
    gm1 = gt((-1, 0), c, p)
    assert abs(gm1 - ((-1) ** Q) * g1) < 1e-9                             # twist at -1
    assert abs(gt((1, 0), cb, p) - gm1.conjugate()) < 1e-9                # conjugation rule, nu = 1
    for bb in (1, 3, 5, 7):
        if bb % p == 0:
            continue
        nub = mul((0, -1), (bb ** 3, 0))                                  # -i b^3
        nu8 = mul((8, 0), nub)
        gnu, g8 = gt(nub, c, p), gt(nu8, c, p)
        gnub, g8b = gt(nub, cb, p), gt(nu8, cb, p)
        chib = chi[bb % p]
        assert abs(gnu - (chib ** 3).conjugate() * gmi) < 1e-9             # twist at m^3
        assert abs(g8 - (I ** 3).conjugate() * gnu) < 1e-9                  # twist at 8 at J
        assert abs(gnub - gnu.conjugate()) < 1e-9                           # conjugation rule
        assert abs(g8b - ((-I) ** 3).conjugate() * gnub) < 1e-9             # twist at 8 at conj J
        for n in (-1, 0, 1, 2):
            lhs = tau * u ** n * chi[bb % p]
            rhs = -0.5 * ((gt(nub, c, p) - I * gt(nu8, c, p)) * u ** n
                          + (gt(nub, cb, p) - I * gt(nu8, cb, p)) * u.conjugate() ** n)
            assert abs(lhs - rhs) < 1e-9
    for n in (-1, 0, 1, 2):
        lhs = eta * (tau * u ** n).real
        rhs = (gt((1, 0), c, p) * u ** n + gt((1, 0), cb, p) * u.conjugate() ** n) / (2 * I)
        assert abs(lhs - rhs) < 1e-9
    count += 1
print(f"OK  dictionary, pinned form, chi(a), i^Q, (2/J)_4, the hypotheses of reduce_first and reduce_second, and both class-sum identities at all {count} primes p = 5 mod 8, 13 <= p < {BOUND}")
