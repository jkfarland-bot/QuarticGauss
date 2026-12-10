# QuarticGauss

Lean 4 / Mathlib formalization of quartic Gauss sums over `Z[i]` at primes of degree one, in the normalization of C. David, A. Dunn, A. Hamieh and H. Lin (arXiv:2306.11875v5): the quartic residue symbol and the Gauss sum are defined for the actual objects, the passage to Dirichlet Gauss sums of a quartic character modulo `p` is proved, and the pinned family `p ≡ 5 (mod 8)`, `χ(2) = i`, is written as sums of these Gauss sums over the two primes above `p`, with the numerators `-im³`, `-8im³` and `1`.

Companion paper: J. S. Farland, *Pinned quartic Gauss sums as class sums, and the dictionary with Dirichlet Gauss sums, formalized in Lean* (Zenodo, 2026), doi:[10.5281/zenodo.24988607](https://doi.org/10.5281/zenodo.24988607).

Software archive: doi:[10.5281/zenodo.24987838](https://doi.org/10.5281/zenodo.24987838) (all versions).

## Statements

The dictionary (`QuarticGauss/Dictionary.lean`). For `c = a + bi` of norm `p = a² + b²`:

- `trace_div`: `d/c + conj(d/c) = 2ad/(a² + b²)` for real `d`.
- `etilde_eq`: the standard additive character of `ZMod p` at `2ad` is `exp(2πi (d/c + conj(d/c)))`, that is `ẽ(d/c)`.
- `dictionary`: for a character `χ` and an additive character `ψ` of `ZMod p`, and `2a ≢ 0`, `Σ_x χ(x) ψ(2ax) = conj(χ(2a)) τ(χ, ψ)`. With `ψ` standard and `χ = (·/c)₄`, the left side is `g₄(c) = √p g̃₄(c)` (unnormalized); `g4_eq_gaussSum` below proves this for the actual Gauss sum.
- `dictionary_pinned`: if `χ(2) = i`, then `τ(χ, ψ) = i χ(a) Σ_x χ(x) ψ(2ax)`.

The two normalizations (`QuarticGauss/Norm.lean`). For the Jacobi sum `J = a + bi`, `a ≡ 3 (mod 4)`, `b ≡ 6 (mod 8)`, quartic reciprocity gives `χ(a) = -i^{(a² - 1)/4}`; then:

- `Q_odd`: `p ≡ 5 (mod 8)` and `Q = (p - 1)/4` is odd.
- `chi_a_eq`: `-i^{(a² - 1)/4} = i^{Q + 1}`.
- `chi_a_value`: this is `1` for `a ≡ 3 (mod 8)` and `-1` for `a ≡ 7 (mod 8)`.
- `I_pow_Q`: `i^Q = i η(p)`, `η(p) = (-1)^{(p - 5)/8}`.

The class sums (`QuarticGauss/Reduce.lean`), with `τ = τ(χ)/√p`, `u = J/|J|`, `ν_b = -ib³`, `χ_b = χ(b)`, from the twist rule at `m = -i, b³, 8, -1` with the symbol values `(-i/ϖ)₄ = (-1)^Q i^Q`, `(b³/ϖ)₄ = χ_b³`, `(8/ϖ)₄ = i³`, `(8/ϖ̄)₄ = (-i)³`, `(-1/ϖ)₄ = (-1)^Q`, and conjugation `g(ν, ϖ̄) = conj(g(-ν̄, ϖ))`, all as hypotheses (these two statements are identities among complex numbers; they contain no Gauss sums over `Z[i]`):

- `reduce_first`: `τ uⁿ χ_b = -½ Σ_{c ∈ {ϖ, ϖ̄}} (g̃(ν_b, c) - i g̃(8ν_b, c)) (c/|c|)ⁿ`.
- `reduce_second`: `η(p) Re(τ uⁿ) = (1/2i) Σ_{c ∈ {ϖ, ϖ̄}} g̃(1, c) (c/|c|)ⁿ`.

The actual Gauss sums (`QuarticGauss/SplitPrime.lean`). Definitions: `etilde z = exp(2πi (z + conj z))`; `qsym c d`, the quartic residue symbol `(d/c)₄`: `0` if `c ∣ d`, otherwise the power of `i` congruent to `d^Q` modulo `c`, `Q = (N(c) - 1)/4` (by the divisibility conditions in `Z[i]`); `g4 c ν = Σ_{d ∈ Z[i]/(c)} (d/c)₄ ẽ(νd/c)`, a sum over the residue ring, each class represented by `Quotient.out`. For `c = a + bi` with `a² + b² = p` prime and `p ≠ 2` (the conjugate prime is written `a + (-b)i`):

- `residue_bijective`: the integers `0, …, p - 1` represent `Z[i]/(c)`.
- `g4_eq_sum`: `g4 c ν` is the sum over `t ∈ ZMod p` of `(t/c)₄ ẽ(νt/c)`.
- `qsym_mul`: `(dd'/c)₄ = (d/c)₄ (d'/c)₄`.
- `exists_mulChar`: some character `χ` of `ZMod p` agrees with `(·/c)₄` on the integers.
- `qsym_I`, `qsym_neg_one`: `(i/c)₄ = i^Q` and `(-1/c)₄ = (-1)^Q`.
- `qsym_star`: `(d̄/c̄)₄ = conj((d/c)₄)`.
- `g4_eq_gaussSum`: for such a `χ` and `ν` prime to `c`, `g₄(ν, c) = conj((2aν/c)₄) τ(χ)`, with `τ(χ)` Mathlib's `gaussSum` for the standard additive character of `ZMod p`.
- `g4_twist`: `g₄(rν, c) = conj((r/c)₄) g₄(ν, c)` for `r`, `ν` prime to `c`.
- `g4_star`: `g₄(ν, c̄) = conj(g₄(-ν̄, c))` for `ν̄` prime to `c`.
- `class_sum_first`, `class_sum_second`: for `p ≡ 5 (mod 8)`, `c` pinned by `(2/c)₄ = i`, the value `(a/c)₄ = i^{Q+1}` as a hypothesis (version 1.2 proves it for primary `c` as `qsym_a_primary`, and `class_sum_first_primary`, `class_sum_second_primary` drop the hypothesis), `χ` as above, `m` prime to `p`, `ν = -im³` and every integer `n`: `τ̂ (c/√p)ⁿ (m/c)₄ = -½ Σ_{c' ∈ {c, c̄}} (g̃(ν, c') - i g̃(8ν, c')) (c'/√p)ⁿ` and `η(p) Re(τ̂ (c/√p)ⁿ) = (1/2i) Σ_{c' ∈ {c, c̄}} g̃(1, c') (c'/√p)ⁿ`, with `τ̂ = τ(χ)/√p`, `g̃ = g₄/√p` and `η(p) = (-1)^{(p - 5)/8}`. These are the identities of Theorem A for the actual Gauss sums, with the reciprocity value `(a/c)₄` as a hypothesis.

The reciprocity value (`QuarticGauss/Bridge.lean`, version 1.2). The folder `QuarticGauss/Reciprocity` contains the development files of [Reciprocity](https://github.com/jkfarland-bot/Reciprocity) (doi:[10.5281/zenodo.25058505](https://doi.org/10.5281/zenodo.25058505)) at commit `f52d12a`, with only the module paths changed, so the package depends on Mathlib alone. They prove quartic reciprocity over `Z[i]` for the symbol `Reciprocity.qres` with values in `Z[i]`; `qsym` is its image in `ℂ` (`qsym_eq_qres`). For `c = a + bi` with `a² + b² = p ≡ 5 (mod 8)` prime, `b` even and `a ≡ 3 (mod 4)`:

- `qsym_a_primary`: `(a/c)₄ = i^((p-1)/4 + 1)`.
- `class_sum_first_primary`, `class_sum_second_primary`: the two identities of Theorem A, as `class_sum_first` and `class_sum_second`, with the hypothesis on `(a/c)₄` replaced by `b` even and `a ≡ 3 (mod 4)`. With these, Theorem A is proved in Lean with no hypothesis beyond the pinning `(2/c)₄ = i` and the normalization of `c`.

The Jacobi sum (`QuarticGauss/JacobiPinned.lean`, version 1.2). For `p ≡ 5 (mod 8)` prime and a quartic character `χ` of `ZMod p` (`χ⁴ = 1`) with `χ(2) = i`, with values in `ℂ`:

- `jacobiSum_pinned`: `J(χ, χ) = a + bi` for some integers with `a² + b² = p`, `χ(n) = (n/(a+bi))₄` for every integer `n`, `a ≡ 3 (mod 4)` and `b ≡ 6 (mod 8)`.
- `jacobiSum_induces`, `jacobiSum_re_mod_four`, `jacobiSum_im_mod_eight`: the same three facts, each for given `a`, `b` with `J(χ, χ) = a + bi`.
- `class_sum_first_jacobi`, `class_sum_second_jacobi`: the two identities of Theorem A at `c = J(χ, χ)`, with hypotheses only on `p` and `χ`. This is Theorem A as the paper states it.

The proof: `χ` is induced by a prime `π` of norm `p` with `Im π` even or by its conjugate (a generator of `(ZMod p)ˣ`, and `χ(2) = i` rules out the characters of order 1 and 2); `J = ±π` (Reciprocity); pairing `t` with `1 - t` gives `J ≡ 1 (mod 2 + 2i)` when `χ(2) = i`, so `J` is primary; and `(2/J)₄ = i^(ab/2) = i` (Reciprocity) gives `a ≡ 3 (mod 4)` and `b ≡ 6 (mod 8)`.

The square of the Gauss sum (`QuarticGauss/GaussSquare.lean`, version 1.2). For `c = a + bi` primary (`b` even, `a + b ≡ 1 (mod 4)`) of prime norm `p`:

- `g4_sq`: `(g₄(1, c)/√p)² = -c/√p`, that is `g̃(c)² = -c/|c|`. This is the input that SignCollapse takes as a hypothesis for primes of degree one; here it holds for the actual Gauss sums. The proof uses the dictionary `g₄(1, c) = conj(χ(2a)) τ(χ)`, `τ(χ)² = J(χ, χ) τ(χ²)` (Mathlib), that `χ²` is the Legendre symbol, Gauss's theorem `τ(χ²) = √p` (Reciprocity), `χ(a)² = 1`, `χ(2)² = (2/p)`, and `J(χ, χ) = ∓c` from the congruence `J ≡ p - 3 + χ(1/2)² (mod 2 + 2i)`.

Toolchain: `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`.

```
lake exe cache get
lake build
bash scripts/verify-comparator.sh
python3 numerics/quarticgauss_check.py
```

`QuarticGauss/Challenge.lean` imports only Mathlib, restates the four definitions verbatim and states the 32 theorems of QuarticGauss; it also restates the five definitions of the included Reciprocity files (`gi`, `qexp`, `qres`, `ipow`, `IsPrimary`, in the namespace `Reciprocity`) and states their twelve theorems (quartic reciprocity with its supplements, the rational laws, and Gauss's theorem on the sign of the quadratic Gauss sum); `QuarticGauss/Solution.lean` proves each with the same name and type from the development. Lean's comparator (`scripts/verify-comparator.sh`, which needs bubblewrap) checks the 44 theorems listed in `comparator.json`, with the definitions their statements use, against the development, and replays the proofs in the Lean, nanoda and con-ron kernels. `comparator.json` lists no definition targets. No `sorry`, no `native_decide`; the axioms are `propext`, `Quot.sound` and `Classical.choice`.

The script in `numerics/` checks the statements on examples; `numerics/README.md` says what each check tests, over what range, and whether it is exact or floating point. It is not part of the formal verification.

## AI assistance

The Lean code and the numerical script were drafted and repaired by Claude (Anthropic), an AI model, and compiled with lake; every proof is checked by the Lean kernel and the statements by Lean's comparator. The author, Joseph S. Farland, chose the scope and the statements, directed the work, and is responsible for the contents. A separate instance of Claude Sonnet (Anthropic), with no part in writing the development, compared the 10 Challenge statements of version 1.0.0 with the companion paper on 8 December 2026; its report is `review/challenge_review_2026-12-08.md`. The twelve statements and four definitions added in version 1.1.0, after Palomar's review of 9 December 2026, and the ten statements added in version 1.2.0 were reviewed by a second independent instance on 10 December 2026 (`review/challenge_review_2026-12-10.md`), which recomputed three of them and required one fix, a count in the numerics. No external human reviewer has checked the formalization.
