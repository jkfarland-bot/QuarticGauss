# Numerical checks

`quarticgauss_check.py` (Python 3, standard library only) checks the statements of `QuarticGauss/Challenge.lean`, and the inputs that enter them as hypotheses, on the actual Gauss sums. It is not part of the formal verification. Output: `quarticgauss_check_out.txt`.

```
python3 quarticgauss_check.py > quarticgauss_check_out.txt
```

At every prime `p ≡ 5 (mod 8)` with `13 ≤ p < 1200` (50 primes), from the definitions: the quartic character `χ` with `χ(2) = i` (from a primitive root), the Jacobi sum `J = J(χ, χ)`, `τ(χ)`, and `g̃₄(ν, c)` at `c = J` and `c = J̄` (sum over the residues `0, …, p - 1`, symbol `d^{(p-1)/4}` modulo `c`). Integer facts are exact; complex values are double precision with tolerance `1e-9` (`1e-12` for fourth roots of unity). It checks:

- `J = a + bi` with `a² + b² = p`, `a ≡ 3 (mod 4)`, `b ≡ 6 (mod 8)`, and `(x/J)₄ = χ(x)` for `1 ≤ x < p` (inputs of the paper, not formalized);
- `dictionary` and `dictionary_pinned`: `g̃₄(J) = conj(χ(2a)) τ(χ)/√p` and `τ(χ)/√p = i χ(a) g̃₄(J)`;
- `Q_odd`, and `χ(a) = -i^{(a² - 1)/4} = i^{Q + 1}` with the value by `a mod 8` (the first equality is derived in the paper from quartic reciprocity and is not formalized; `chi_a_eq` and `chi_a_value` are);
- `I_pow_Q`: `i^Q = i η(p)`;
- `reduce_first` for `b ∈ {1, 3, 5, 7}` prime to `p` and `n ∈ {-1, 0, 1, 2}`, and `reduce_second` for `n ∈ {-1, 0, 1, 2}`, on the Gauss sums themselves (so the hypotheses of both statements are tested through their conclusions).

`trace_div` and `etilde_eq` are not tested separately; they enter every evaluation of `g̃₄`.
