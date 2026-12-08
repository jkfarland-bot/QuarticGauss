# QuarticGauss

Lean 4 / Mathlib formalization of the passage between quartic Gauss sums over `Z[i]` at primes of degree one, in the normalization of C. David, A. Dunn, A. Hamieh and H. Lin (arXiv:2306.11875v5), and Dirichlet Gauss sums of a quartic character modulo `p`, and of the reduction of the pinned family `p ≡ 5 (mod 8)`, `χ(2) = i`, to sums over the class `c ≡ 1 + λ³ (mod 4)` with the numerators `-ib³` and `-8ib³`.

## Statements

The dictionary (`QuarticGauss/Dictionary.lean`). For `c = a + bi` of norm `p = a² + b²`:

- `trace_div`: `d/c + conj(d/c) = 2ad/(a² + b²)` for real `d`.
- `etilde_eq`: the standard additive character of `ZMod p` at `2ad` is `exp(2πi (d/c + conj(d/c)))`, that is `ẽ(d/c)`.
- `dictionary`: for a character `χ` and an additive character `ψ` of `ZMod p`, and `2a ≢ 0`, `Σ_x χ(x) ψ(2ax) = conj(χ(2a)) τ(χ, ψ)`. With `ψ` standard this is `g₄(c) = conj(χ(2a)) τ(χ)`.
- `dictionary_pinned`: if `χ(2) = i`, then `τ(χ, ψ) = i χ(a) Σ_x χ(x) ψ(2ax)`.

The two normalizations (`QuarticGauss/Norm.lean`). For the Jacobi sum `J = a + bi`, `a ≡ 3 (mod 4)`, `b ≡ 6 (mod 8)`, quartic reciprocity gives `χ(a) = -i^{(a² - 1)/4}`; then:

- `Q_odd`: `p ≡ 5 (mod 8)` and `Q = (p - 1)/4` is odd.
- `chi_a_eq`: `-i^{(a² - 1)/4} = i^{Q + 1}`.
- `chi_a_value`: this is `1` for `a ≡ 3 (mod 8)` and `-1` for `a ≡ 7 (mod 8)`.
- `I_pow_Q`: `i^Q = i η(p)`, `η(p) = (-1)^{(p - 5)/8}`.

The class sums (`QuarticGauss/Reduce.lean`), with `τ = τ(χ)/√p`, `u = J/|J|`, `ν_b = -ib³`, `χ_b = χ(b)`, from the twist rule at `m = -i, b³, 8, -1` with the symbol values `(-i/ϖ)₄ = (-1)^Q i^Q`, `(b³/ϖ)₄ = χ_b³`, `(8/ϖ)₄ = i³`, `(8/ϖ̄)₄ = (-i)³`, `(-1/ϖ)₄ = (-1)^Q`, and conjugation `g(ν, ϖ̄) = conj(g(-ν̄, ϖ))`, all as hypotheses:

- `reduce_first`: `τ uⁿ χ_b = -½ Σ_{c ∈ {ϖ, ϖ̄}} (g̃(ν_b, c) - i g̃(8ν_b, c)) (c/|c|)ⁿ`.
- `reduce_second`: `η(p) Re(τ uⁿ) = (1/2i) Σ_{c ∈ {ϖ, ϖ̄}} g̃(1, c) (c/|c|)ⁿ`.

Toolchain: `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`.

```
lake exe cache get
lake build
bash scripts/verify-comparator.sh
python3 check/statements.py
```

The comparator replays `Solution` against `Challenge` in the Lean, nanoda and con-ron kernels. No `sorry`, no `native_decide`; the axioms are `propext`, `Quot.sound` and `Classical.choice`.

`check/statements.py` computes, at every prime `p ≡ 5 (mod 8)` with `13 ≤ p < 1200` (50 primes), the pinned character, the Jacobi sum and the Gauss sums `g̃₄(ν, c)` from their definitions, and checks the dictionary, the value of `χ(a)`, `i^Q = i η(p)` and both class-sum identities for `b ∈ {1, 3, 5, 7}` and `n ∈ {-1, 0, 1, 2}`.
