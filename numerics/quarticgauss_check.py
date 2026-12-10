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

# ---------------------------------------------------------------------------------------------
# Part 2: the definitions of QuarticGauss/SplitPrime.lean, computed literally.
# qsym: the if-chain on c | d^Q - u in Z[i], Q = (N(c) - 1)/4; g4: a sum over one representative
# of each class of Z[i]/(c), the representatives found by testing divisibility by c over the box
# 0 <= x, y < p (so not the integers 0..p-1). Exact integer arithmetic for the symbol, floating
# point (1e-9) for the sums. Every c = a + bi with a^2 + b^2 = p prime, p = 1 mod 4, p < BOUND2,
# all eight choices of signs and order of (a, b).
BOUND2 = int(sys.argv[2]) if len(sys.argv) > 2 else 110

def gdiv(c, z, p):
    """c | z in Z[i], for c of norm p: z conj(c) = 0 mod p."""
    w = mul(z, (c[0], -c[1]))
    return w[0] % p == 0 and w[1] % p == 0

def gpow(d, k, p):
    r, x = (1, 0), (d[0] % p, d[1] % p)
    while k:
        if k & 1:
            r = (mul(r, x)[0] % p, mul(r, x)[1] % p)
        x = (mul(x, x)[0] % p, mul(x, x)[1] % p)
        k >>= 1
    return r

def qsym_def(c, d, p):
    if gdiv(c, d, p):
        return 0
    z = gpow(d, (p - 1) // 4, p)
    for u, val in (((1, 0), 1), ((0, 1), I), ((-1, 0), -1), ((0, -1), -I)):
        if gdiv(c, (z[0] - u[0], z[1] - u[1]), p):
            return val
    return 0

def etilde(z):
    return cmath.exp(2j * math.pi * (z + z.conjugate()))

def reps(c, p):
    out = []
    for x in range(p):
        for y in range(p):
            if not any(gdiv(c, (x - r[0], y - r[1]), p) for r in out):
                out.append((x, y))
    return out

def g4_def(c, nu, p, R):
    s = 0
    for r in R:
        z = mul(mul(nu, r), (c[0], -c[1]))
        s += qsym_def(c, r, p) * etilde(complex(z[0], z[1]) / p)
    return s

def g4_int(c, nu, p):
    s = 0
    for t in range(p):
        z = mul(mul(nu, (t, 0)), (c[0], -c[1]))
        s += qsym_def(c, (t, 0), p) * etilde(complex(z[0], z[1]) / p)
    return s

tested = 0
pinned = 0
for p in range(5, BOUND2):
    if not (is_prime(p) and p % 4 == 1):
        continue
    a0 = next(x for x in range(1, p) if math.isqrt(p - x * x) ** 2 == p - x * x)
    b0 = math.isqrt(p - a0 * a0)
    for (a, b) in {(sa * x, sb * y) for (x, y) in ((a0, b0), (b0, a0)) for sa in (1, -1) for sb in (1, -1)}:
        c, cb = (a, b), (a, -b)
        R = reps(c, p)
        assert len(R) == p                                                   # |Z[i]/(c)| = p
        assert all(not gdiv(c, (x - y, 0), p) for x in range(p) for y in range(x))   # residue_bijective
        chi = {t: qsym_def(c, (t, 0), p) for t in range(p)}
        tau = sum(chi[t] * e(t / p) for t in range(p))
        for t in range(1, p):
            for s2 in range(1, p, max(1, p // 7)):
                assert chi[t * s2 % p] == chi[t] * chi[s2]                   # character on ZMod p
        assert qsym_def(c, (0, 1), p) == I ** (((p - 1) // 4) % 4)           # qsym_I
        assert qsym_def(c, (-1, 0), p) == (-1) ** ((p - 1) // 4)             # qsym_neg_one
        nus = [(1, 0), (0, 1), (2, -3), (-1, 4), (5, 1), (3, 3)]
        for d in nus:
            for d2 in nus:
                assert qsym_def(c, mul(d, d2), p) == qsym_def(c, d, p) * qsym_def(c, d2, p)   # qsym_mul
            assert qsym_def(cb, (d[0], -d[1]), p) == complex(qsym_def(c, d, p)).conjugate()    # qsym_star
        for nu in nus:
            g = g4_def(c, nu, p, R)
            assert abs(g - g4_int(c, nu, p)) < 1e-9                          # g4_eq_sum
            if gdiv(c, nu, p):
                continue
            two_a_nu = mul((2 * a, 0), nu)
            assert abs(g - complex(qsym_def(c, two_a_nu, p)).conjugate() * tau) < 1e-9   # g4_eq_gaussSum
            for r in nus:
                if not gdiv(c, r, p):
                    assert abs(g4_def(c, mul(r, nu), p, R) - complex(qsym_def(c, r, p)).conjugate() * g) < 1e-9  # g4_twist
            if not gdiv(c, (nu[0], -nu[1]), p):
                assert abs(g4_def(cb, nu, p, reps(cb, p)) - g4_def(c, (-nu[0], nu[1]), p, R).conjugate()) < 1e-9  # g4_star
        # class sums (class_sum_first, class_sum_second): the pinned case, p = 5 mod 8, with the
        # hypotheses (2/c)_4 = i and (a/c)_4 = i^(Q+1) checked
        Q = (p - 1) // 4
        if p % 8 == 5 and qsym_def(c, (2, 0), p) == I and qsym_def(c, (a, 0), p) == I ** ((Q + 1) % 4):
            Rb = reps(cb, p)
            sp = math.sqrt(p)
            u, ub = complex(a, b) / sp, complex(a, -b) / sp
            for m in (1, 3, -5, 7):
                if m % p == 0:
                    continue
                nu = mul((0, -1), (m ** 3, 0))
                nu8 = mul((8, 0), nu)
                for n in (-1, 0, 1, 2):
                    lhs = tau / sp * u ** n * qsym_def(c, (m, 0), p)
                    rhs = -0.5 * ((g4_def(c, nu, p, R) / sp - I * g4_def(c, nu8, p, R) / sp) * u ** n
                                  + (g4_def(cb, nu, p, Rb) / sp - I * g4_def(cb, nu8, p, Rb) / sp) * ub ** n)
                    assert abs(lhs - rhs) < 1e-9
            for n in (-1, 0, 1, 2):
                lhs = (-1) ** ((p - 5) // 8) * (tau / sp * u ** n).real
                rhs = (g4_def(c, (1, 0), p, R) / sp * u ** n + g4_def(cb, (1, 0), p, Rb) / sp * ub ** n) / (2 * I)
                assert abs(lhs - rhs) < 1e-9
            pinned += 1
        tested += 1
print(f"OK  the SplitPrime definitions computed literally (symbol by divisibility in Z[i], g4 over representatives of Z[i]/(c)), "
      f"for all {tested} choices of c = a + bi with a^2 + b^2 = p, p = 1 mod 4 prime, p < {BOUND2}: residue system, character, "
      f"symbol values at i and -1, multiplicativity, conjugate prime, g4 as a sum over ZMod p, g4 = conj((2a nu/c)_4) tau, "
      f"twist rule, conjugation rule, and both class-sum identities at the {pinned} pinned c with (a/c)_4 = i^(Q+1), m in {{1, 3, -5, 7}}, n in {{-1, 0, 1, 2}}")

# ---------------------------------------------------------------------------------------------
# Part 3 (version 1.2): the reciprocity value, now proved from Reciprocity. For every c = a + bi
# with a^2 + b^2 = p, p = 5 mod 8 prime, p < BOUND3, b even and a = 3 mod 4 (two such c per p):
# qsym_a_primary, (a/c)_4 = i^((p-1)/4 + 1), with the symbol by divisibility in Z[i] (exact).
BOUND3 = int(sys.argv[3]) if len(sys.argv) > 3 else 2000
count3 = 0
for p in range(13, BOUND3):
    if not (is_prime(p) and p % 8 == 5):
        continue
    for a in range(-p, p + 1):
        b2 = p - a * a
        if b2 < 0:
            continue
        b = int(round(math.sqrt(b2)))
        if b * b != b2:
            continue
        for bb in {b, -b}:
            if bb % 2 == 0 and a % 4 == 3:
                assert qsym_def((a, bb), (a, 0), p) == I ** ((((p - 1) // 4) + 1) % 4)
                count3 += 1
print(f"OK  qsym_a_primary: (a/c)_4 = i^((p-1)/4 + 1) at all {count3} primary c = a + bi of prime norm p = 5 mod 8, p < {BOUND3}")

# ---------------------------------------------------------------------------------------------
# Part 4 (version 1.2): g4_sq, (g4(1, c)/sqrt p)^2 = -c/|c| at every primary c = a + bi
# (b even, a + b = 1 mod 4) of prime norm p = 1 mod 4, p < BOUND4. The symbol by divisibility in
# Z[i] (exact); g4(1, c) as the sum over t mod p of (t/c)_4 e(2at/p) (g4_eq_sum, Lemma 3.1);
# double precision, tolerance 1e-8.
BOUND4 = int(sys.argv[4]) if len(sys.argv) > 4 else 600
count4 = 0
for p in range(5, BOUND4):
    if not (is_prime(p) and p % 4 == 1):
        continue
    for a in range(-p, p + 1):
        b2 = p - a * a
        if b2 < 0:
            continue
        b = int(round(math.sqrt(b2)))
        if b * b != b2:
            continue
        for bb in {b, -b}:
            if bb % 2 == 0 and (a + bb) % 4 == 1:
                g = sum(qsym_def((a, bb), (t, 0), p) * e(2 * a * t / p) for t in range(p))
                c = complex(a, bb)
                assert abs((g / math.sqrt(p)) ** 2 + c / abs(c)) < 1e-8
                count4 += 1
print(f"OK  g4_sq: (g4(1, c)/sqrt p)^2 = -c/|c| at all {count4} primary c = a + bi of prime norm p = 1 mod 4, p < {BOUND4}")
