# Numerical checks

`quarticgauss_check.py` (Python 3, standard library only) checks the statements of `QuarticGauss/Challenge.lean`, and the inputs that enter them as hypotheses, on the actual Gauss sums (Parts 1, 3 and 4 compute them through the dictionary of `g4_eq_sum` and `etilde_eq`; Part 2 computes the definitions literally). It is not part of the formal verification. Output: `quarticgauss_check_out.txt`.

```
python3 quarticgauss_check.py > quarticgauss_check_out.txt
```

At every prime `p ≡ 5 (mod 8)` with `13 ≤ p < 1200` (50 primes), from the definitions: the quartic character `χ` with `χ(2) = i` (from a primitive root), the Jacobi sum `J = J(χ, χ)`, `τ(χ)`, and `g̃₄(ν, c)` at `c = J` and `c = J̄` (sum over the residues `0, …, p - 1`, symbol `d^{(p-1)/4}` modulo `c`). `J` is computed in floating point and rounded to the nearest Gaussian integer (the script asserts that it is within `1e-9` of it), so the integer facts about `a` and `b` are exact for the rounded value; other complex values are double precision with tolerance `1e-9` (`1e-12` for fourth roots of unity). Everything is tested at the pinned instances only: the standard additive character, the pinned `χ` and `a = Re J`; the general statements for arbitrary `χ`, `ψ` and `a` are not sampled. It checks:

- `J = a + bi` with `a² + b² = p`, `a ≡ 3 (mod 4)`, `b ≡ 6 (mod 8)`, `(x/J)₄ = χ(x)` for `1 ≤ x < p`, and `(2/J)₄ = i^{ab/2}` (used in the proof of `jacobiSum_pinned`, through the Reciprocity supplement for 2; not a separate statement);
- `dictionary` and `dictionary_pinned`: `g̃₄(J) = conj(χ(2a)) τ(χ)/√p` and `τ(χ)/√p = i χ(a) g̃₄(J)`;
- `Q_odd`, and `χ(a) = -i^{(a² - 1)/4} = i^{Q + 1}` with the value by `a mod 8` (the first equality is derived in the paper from quartic reciprocity; version 1.2 proves `(a/c)₄ = i^{Q+1}` as `qsym_a_primary`; `chi_a_eq` and `chi_a_value` are formalized);
- `I_pow_Q`: `i^Q = i η(p)`;
- each hypothesis of `reduce_first` and `reduce_second` on the Gauss sums themselves: the pinned dictionary with `χ(a) = i^{Q+1}`, the twist rule at `m = -i, m³ (odd m), 8, -1` with the stated symbol values, and the conjugation rule;
- the two conclusions, for odd `m ∈ {1, 3, 5, 7}` prime to `p` and `n ∈ {-1, 0, 1, 2}`.

`trace_div` and `etilde_eq` are not tested separately; they enter every evaluation of `g̃₄`.

Part 2 computes the definitions of `QuarticGauss/SplitPrime.lean` literally, for every `c = a + bi` with `a² + b² = p`, `p ≡ 1 (mod 4)` prime, `p < 110` (all eight choices of signs and order of `a, b`; 104 elements `c`): `qsym` by the divisibility conditions on `d^Q` in `Z[i]` (exact integer arithmetic), and `g4` as a sum over one representative of each class of `Z[i]/(c)`, the representatives found by testing divisibility by `c` over the box `0 ≤ x, y < p` (so they are not the integers `0, …, p - 1`). Sums are double precision with tolerance `1e-9`. It checks:

- that `Z[i]/(c)` has `p` classes and that `0, …, p - 1` lie in distinct classes (`residue_bijective`);
- `g4_eq_sum`, for six numerators `ν`;
- that the symbol is a character on `ZMod p` (`exists_mulChar`, on a sample of pairs), `qsym_I`, `qsym_neg_one`, and `qsym_mul` and `qsym_star` on six elements;
- `g4_eq_gaussSum`, `g4_twist` (six `r`) and `g4_star` for the six numerators prime to `c`;
- `class_sum_first` and `class_sum_second` at the eight `c` with `p ≡ 5 (mod 8)` that satisfy the two hypotheses `(2/c)₄ = i` and `(a/c)₄ = i^{Q+1}` (checked), for `m ∈ {1, 3, -5, 7}` and `n ∈ {-1, 0, 1, 2}`.

Part 3 (version 1.2) checks `qsym_a_primary` in exact arithmetic: `(a/c)₄ = i^((p-1)/4 + 1)` at every `c = a + bi` with `a² + b² = p ≡ 5 (mod 8)` prime, `p < 2000`, `b` even and `a ≡ 3 (mod 4)` (158 elements `c`). The two `_primary` class-sum theorems combine this with `class_sum_first` and `class_sum_second`, which Part 2 checks.

The statements of `QuarticGauss/JacobiPinned.lean` are checked in Part 1, which computes `χ` from a primitive root with `χ(2) = i`, the Jacobi sum `J` and the symbol modulo `J` at each prime: `J = a + bi` with `a² + b² = p`, `a ≡ 3 (mod 4)`, `b ≡ 6 (mod 8)` and `(x/J)₄ = χ(x)` for `1 ≤ x < p`, and both class-sum identities at `c = J`.

Part 4 (version 1.2) checks `g4_sq`: `(g₄(1, c)/√p)² = -c/|c|` at every primary `c = a + bi` (`b` even, `a + b ≡ 1 (mod 4)`) of prime norm `p ≡ 1 (mod 4)`, `p < 600` (102 elements `c`), with `g₄(1, c)` as the sum over `t mod p` of `(t/c)₄ e(2at/p)`, in double precision with tolerance `1e-8`.

Usage: `python3 quarticgauss_check.py [bound1] [bound2] [bound3] [bound4]`, defaults 1200, 110, 2000 and 600.
