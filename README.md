# QuarticGauss

Lean 4 / Mathlib formalization of the passage between quartic Gauss sums over `Z[i]` at primes of degree one, in the normalization of C. David, A. Dunn, A. Hamieh and H. Lin (arXiv:2306.11875v5), and Dirichlet Gauss sums of a quartic character modulo `p`, and of the reduction of the pinned family `p ≡ 5 (mod 8)`, `χ(2) = i`, to sums over the class `c ≡ 1 + λ³ (mod 4)` with the numerators `-ib³` and `-8ib³`.

Companion paper: J. S. Farland, *Pinned quartic Gauss sums as class sums, and the dictionary with Dirichlet Gauss sums, formalized in Lean* (Zenodo, 2026), doi:[10.5281/zenodo.24988607](https://doi.org/10.5281/zenodo.24988607).

Software archive: doi:[10.5281/zenodo.24987838](https://doi.org/10.5281/zenodo.24987838) (all versions).

## Statements

The dictionary (`QuarticGauss/Dictionary.lean`). For `c = a + bi` of norm `p = a² + b²`:

- `trace_div`: `d/c + conj(d/c) = 2ad/(a² + b²)` for real `d`.
- `etilde_eq`: the standard additive character of `ZMod p` at `2ad` is `exp(2πi (d/c + conj(d/c)))`, that is `ẽ(d/c)`.
- `dictionary`: for a character `χ` and an additive character `ψ` of `ZMod p`, and `2a ≢ 0`, `Σ_x χ(x) ψ(2ax) = conj(χ(2a)) τ(χ, ψ)`. With `ψ` standard and `χ = (·/c)₄`, the left side is `g₄(c) = √p g̃₄(c)` (unnormalized), so `g̃₄(c) = conj(χ(2a)) τ(χ)/√p`; that reading, which needs the residues modulo `c` to be represented by `0, …, p - 1`, is in the companion paper.
- `dictionary_pinned`: if `χ(2) = i`, then `τ(χ, ψ) = i χ(a) Σ_x χ(x) ψ(2ax)`.

The two normalizations (`QuarticGauss/Norm.lean`). For the Jacobi sum `J = a + bi`, `a ≡ 3 (mod 4)`, `b ≡ 6 (mod 8)`, quartic reciprocity gives `χ(a) = -i^{(a² - 1)/4}`; then:

- `Q_odd`: `p ≡ 5 (mod 8)` and `Q = (p - 1)/4` is odd.
- `chi_a_eq`: `-i^{(a² - 1)/4} = i^{Q + 1}`.
- `chi_a_value`: this is `1` for `a ≡ 3 (mod 8)` and `-1` for `a ≡ 7 (mod 8)`.
- `I_pow_Q`: `i^Q = i η(p)`, `η(p) = (-1)^{(p - 5)/8}`.

The class sums (`QuarticGauss/Reduce.lean`), with `τ = τ(χ)/√p`, `u = J/|J|`, `ν_b = -ib³`, `χ_b = χ(b)`, from the twist rule at `m = -i, b³, 8, -1` with the symbol values `(-i/ϖ)₄ = (-1)^Q i^Q`, `(b³/ϖ)₄ = χ_b³`, `(8/ϖ)₄ = i³`, `(8/ϖ̄)₄ = (-i)³`, `(-1/ϖ)₄ = (-1)^Q`, and conjugation `g(ν, ϖ̄) = conj(g(-ν̄, ϖ))`, all as hypotheses (these two statements are identities among complex numbers; they contain no Gauss sums over `Z[i]`):

- `reduce_first`: `τ uⁿ χ_b = -½ Σ_{c ∈ {ϖ, ϖ̄}} (g̃(ν_b, c) - i g̃(8ν_b, c)) (c/|c|)ⁿ`.
- `reduce_second`: `η(p) Re(τ uⁿ) = (1/2i) Σ_{c ∈ {ϖ, ϖ̄}} g̃(1, c) (c/|c|)ⁿ`.

Toolchain: `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`.

```
lake exe cache get
lake build
bash scripts/verify-comparator.sh
python3 numerics/quarticgauss_check.py
```

`QuarticGauss/Challenge.lean` imports only Mathlib and states the 10 theorems (there are no definitions); `QuarticGauss/Solution.lean` proves each with the same name and type from the development. Lean's comparator (`scripts/verify-comparator.sh`, which needs bubblewrap) checks the 10 theorems listed in `comparator.json` against the development, and replays the proofs in the Lean, nanoda and con-ron kernels. `comparator.json` lists no definition targets. No `sorry`, no `native_decide`; the axioms are `propext`, `Quot.sound` and `Classical.choice`.

The script in `numerics/` checks the statements on examples; `numerics/README.md` says what each check tests, over what range, and whether it is exact or floating point. It is not part of the formal verification.

## AI assistance

The Lean code and the numerical script were drafted and repaired by Claude (Anthropic), an AI model, and compiled with lake; every proof is checked by the Lean kernel and the statements by Lean's comparator. The author, Joseph S. Farland, chose the scope and the statements, directed the work, and is responsible for the contents. A separate instance of Claude Sonnet (Anthropic), with no part in writing the development, compared the Challenge statements with the companion paper on 8 December 2026; its report is `review/challenge_review_2026-12-08.md`. No external human reviewer has checked the formalization.
