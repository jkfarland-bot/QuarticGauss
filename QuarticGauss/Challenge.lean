module

public import Mathlib

@[expose] public section

/-!
# Pinned quartic Gauss sums as class sums (statements)

This file is the statement surface for Lean's comparator. It imports only Mathlib. It restates the
definitions of `QuarticGauss/SplitPrime.lean` (`etilde`, `qexp`, `qsym`, `g4`) verbatim and states each
result with `sorry`; `QuarticGauss/Solution.lean` proves every statement with the same name and type,
using the development in `QuarticGauss/`. Comparator checks the theorems listed in `comparator.json`,
together with the definitions their statements use, against the development.
-/

open Complex ComplexConjugate Real

noncomputable section

namespace QuarticGauss

/-- `d/c + conj(d/c) = 2ad/(a² + b²)` for `c = a + bi` and real `d`. -/
theorem trace_div (a b d : ℝ) (h : a ^ 2 + b ^ 2 ≠ 0) :
    (d : ℂ) / (a + b * I) + conj ((d : ℂ) / (a + b * I)) = ((2 * a * d / (a ^ 2 + b ^ 2) : ℝ) : ℂ) := by
  sorry

/-- The standard additive character of `ZMod p` at `2ad` is `exp(2πi (d/c + conj(d/c)))`, that
is `ẽ(d/c)`. -/
theorem etilde_eq (p : ℕ) [NeZero p] (a b d : ℤ) (hp : a ^ 2 + b ^ 2 = p) :
    (ZMod.stdAddChar (((2 * a * d : ℤ)) : ZMod p) : ℂ) =
      Complex.exp (2 * π * I * ((d : ℂ) / (a + b * I) + conj ((d : ℂ) / (a + b * I)))) := by
  sorry

/-- **The dictionary.** For `2a` a unit modulo `p`,
`∑_x χ(x) ψ(2a x) = conj(χ(2a)) τ(χ, ψ)`. -/
theorem dictionary {p : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) (ψ : AddChar (ZMod p) ℂ)
    (a : ZMod p) (ha : 2 * a ≠ 0) :
    ∑ x : ZMod p, χ x * ψ (2 * a * x) = conj (χ (2 * a)) * gaussSum χ ψ := by
  sorry

/-- **The pinned form.** If `χ(2) = i` and `2a` is a unit modulo `p`, then
`τ(χ, ψ) = i χ(a) ∑_x χ(x) ψ(2a x)`. -/
theorem dictionary_pinned {p : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ)
    (ψ : AddChar (ZMod p) ℂ) (a : ZMod p) (ha : 2 * a ≠ 0) (h2 : χ 2 = I) :
    gaussSum χ ψ = I * χ a * ∑ x : ZMod p, χ x * ψ (2 * a * x) := by
  sorry

/-- `p = a² + b² ≡ 5 (mod 8)`, and `Q = (p - 1)/4` is odd. -/
theorem Q_odd {a b : ℤ} (ha : a % 4 = 3) (hb : b % 8 = 6) :
    (a ^ 2 + b ^ 2) % 8 = 5 ∧ ((a ^ 2 + b ^ 2 - 1) / 4) % 2 = 1 := by
  sorry

/-- `-i^{(a² - 1)/4} = i^{Q + 1}` with `Q = (a² + b² - 1)/4`. -/
theorem chi_a_eq {a b : ℤ} (ha : a % 4 = 3) (hb : b % 8 = 6) :
    -I ^ ((a ^ 2 - 1) / 4) = I ^ ((a ^ 2 + b ^ 2 - 1) / 4 + 1) := by
  sorry

/-- `-i^{(a² - 1)/4}` is `1` if `a ≡ 3 (mod 8)` and `-1` if `a ≡ 7 (mod 8)`. -/
theorem chi_a_value {a : ℤ} (ha : a % 4 = 3) :
    (a % 8 = 3 → -I ^ ((a ^ 2 - 1) / 4) = 1) ∧ (a % 8 = 7 → -I ^ ((a ^ 2 - 1) / 4) = -1) := by
  sorry

/-- `i^Q = i η(p)`, `η(p) = (-1)^{(p - 5)/8}`, for `p ≡ 5 (mod 8)` and `Q = (p - 1)/4`. -/
theorem I_pow_Q {p : ℤ} (hp : p % 8 = 5) : I ^ ((p - 1) / 4) = I * (-1) ^ ((p - 5) / 8) := by
  sorry

/-- **The first class-sum identity.** -/
theorem reduce_first (k : ℕ) (n : ℤ) (τ u χb g1 gmi gν g8 gνb g8b : ℂ)
    (hχ : χb ^ 4 = 1)
    (hdict : τ = I * I ^ (2 * k + 1 + 1) * g1)
    (htw1 : gmi = conj ((-1) ^ (2 * k + 1) * I ^ (2 * k + 1)) * g1)
    (htw2 : gν = conj (χb ^ 3) * gmi)
    (htw3 : g8 = conj (I ^ 3) * gν)
    (hbar : gνb = conj gν)
    (htw4 : g8b = conj ((-I) ^ 3) * gνb) :
    τ * u ^ n * χb = -(1 / 2) * ((gν - I * g8) * u ^ n + (gνb - I * g8b) * conj u ^ n) := by
  sorry

/-- **The second class-sum identity.** With `Q = 2k + 1` and `η(p) = (-1)^k`. -/
theorem reduce_second (k : ℕ) (n : ℤ) (τ u g1 gm1 g1b : ℂ)
    (hdict : τ = I * I ^ (2 * k + 1 + 1) * g1)
    (htw : gm1 = conj ((-1) ^ (2 * k + 1)) * g1)
    (hbar : g1b = conj gm1) :
    (((-1) ^ k * (τ * u ^ n).re : ℝ) : ℂ) = 1 / (2 * I) * (g1 * u ^ n + g1b * conj u ^ n) := by
  sorry

/-! ## Quartic Gauss sums at split primes of `ℤ[i]`, for the actual objects -/

/-- `ẽ(z) = e(z + conj z) = exp(2πi (z + conj z))`. -/
def etilde (z : ℂ) : ℂ := Complex.exp (2 * π * I * (z + conj z))

/-- The exponent `(N(c) - 1)/4` of the quartic residue symbol. -/
def qexp (c : GaussianInt) : ℕ := (c.norm.toNat - 1) / 4

open Classical in
/-- The quartic residue symbol `(d/c)₄`: `0` if `c ∣ d`, and otherwise the power of `i` congruent to
`d^((N(c) - 1)/4)` modulo `c` (`0` if there is none). -/
def qsym (c d : GaussianInt) : ℂ :=
  if c ∣ d then 0
  else if c ∣ d ^ qexp c - 1 then 1
  else if c ∣ d ^ qexp c - ⟨0, 1⟩ then I
  else if c ∣ d ^ qexp c + 1 then -1
  else if c ∣ d ^ qexp c + ⟨0, 1⟩ then -I
  else 0

/-- The quartic Gauss sum `g₄(ν, c) = ∑_{d mod c} (d/c)₄ ẽ(νd/c)`, a sum over the residue ring
`ℤ[i]/(c)`, each class represented by `Quotient.out`. -/
def g4 (c ν : GaussianInt) : ℂ :=
  ∑ᶠ r : GaussianInt ⧸ Ideal.span {c},
    qsym c (@Quotient.out _ (Submodule.quotientRel (Ideal.span {c})) r) *
      etilde ((ν : ℂ) * ((@Quotient.out _ (Submodule.quotientRel (Ideal.span {c})) r : GaussianInt) : ℂ) / (c : ℂ))

/-- **The integers `0, …, p - 1` represent the residues modulo `c`.** -/
theorem residue_bijective {p : ℕ} [hp : Fact p.Prime] {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) :
    Function.Bijective (fun n : Fin p =>
      (Ideal.Quotient.mk (Ideal.span {(⟨a, b⟩ : GaussianInt)}) ((n : ℕ) : GaussianInt))) := by
  sorry

/-- **`g₄` as a sum over `ZMod p`.** -/
theorem g4_eq_sum {p : ℕ} [hp : Fact p.Prime] {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (ν : GaussianInt) :
    g4 ⟨a, b⟩ ν = ∑ t : ZMod p, qsym ⟨a, b⟩ ((t.val : ℤ) : GaussianInt) *
      etilde ((ν : ℂ) * ((((t.val : ℤ) : GaussianInt)) : ℂ) / ((⟨a, b⟩ : GaussianInt) : ℂ)) := by
  sorry

/-- **Multiplicativity of the symbol.** -/
theorem qsym_mul {p : ℕ} [hp : Fact p.Prime] {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2) (d d' : GaussianInt) :
    qsym ⟨a, b⟩ (d * d') = qsym ⟨a, b⟩ d * qsym ⟨a, b⟩ d' := by
  sorry

/-- **The symbol restricts to a character of `ZMod p`.** -/
theorem exists_mulChar {p : ℕ} [hp : Fact p.Prime] {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2) :
    ∃ χ : MulChar (ZMod p) ℂ, ∀ n : ℤ, χ n = qsym ⟨a, b⟩ n := by
  sorry

/-- `(i/c)₄ = i^Q`. -/
theorem qsym_I {p : ℕ} [hp : Fact p.Prime] {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2) :
    qsym ⟨a, b⟩ ⟨0, 1⟩ = I ^ ((p - 1) / 4) := by
  sorry

/-- `(-1/c)₄ = (-1)^Q`. -/
theorem qsym_neg_one {p : ℕ} [hp : Fact p.Prime] {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2) :
    qsym ⟨a, b⟩ (-1) = (-1) ^ ((p - 1) / 4) := by
  sorry

/-- **The symbol at the conjugate prime.** `(d̄/c̄)₄ = conj((d/c)₄)`. -/
theorem qsym_star {p : ℕ} [hp : Fact p.Prime] {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2) (d : GaussianInt) :
    qsym ⟨a, -b⟩ (star d) = conj (qsym ⟨a, b⟩ d) := by
  sorry

/-- **The quartic Gauss sum at a split prime, for every numerator prime to it.** For `c = a + bi` of
prime norm `p ≠ 2`, a character `χ` of `ZMod p` that agrees with `(·/c)₄` on the integers, and `ν`
prime to `c`: `g₄(ν, c) = conj((2aν/c)₄) τ(χ)`, with `τ(χ)` the Gauss sum for the standard additive
character of `ZMod p`. -/
theorem g4_eq_gaussSum {p : ℕ} [hp : Fact p.Prime] {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2) (χ : MulChar (ZMod p) ℂ)
    (hχ : ∀ n : ℤ, χ n = qsym ⟨a, b⟩ n) {ν : GaussianInt} (hν : ¬ (⟨a, b⟩ : GaussianInt) ∣ ν) :
    g4 ⟨a, b⟩ ν = conj (qsym ⟨a, b⟩ (2 * a * ν)) * gaussSum χ ZMod.stdAddChar := by
  sorry

/-- **The twist rule.** For `r` and `ν` prime to `c`: `g₄(rν, c) = conj((r/c)₄) g₄(ν, c)`. -/
theorem g4_twist {p : ℕ} [hp : Fact p.Prime] {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2) {r ν : GaussianInt}
    (hr : ¬ (⟨a, b⟩ : GaussianInt) ∣ r) (hν : ¬ (⟨a, b⟩ : GaussianInt) ∣ ν) :
    g4 ⟨a, b⟩ (r * ν) = conj (qsym ⟨a, b⟩ r) * g4 ⟨a, b⟩ ν := by
  sorry

/-- **The conjugation rule.** For `ν` with `c ∤ ν̄`: `g₄(ν, c̄) = conj(g₄(-ν̄, c))`. -/
theorem g4_star {p : ℕ} [hp : Fact p.Prime] {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2) {ν : GaussianInt}
    (hν : ¬ (⟨a, b⟩ : GaussianInt) ∣ star ν) :
    g4 ⟨a, -b⟩ ν = conj (g4 ⟨a, b⟩ (-star ν)) := by
  sorry

/-- **The first class-sum identity, for the actual Gauss sums.** Let `p ≡ 5 (mod 8)` be prime,
`ϖ = a + bi` with `a² + b² = p`, pinned by `(2/ϖ)₄ = i`, with `(a/ϖ)₄ = i^(Q+1)`, `Q = (p - 1)/4` (the
value given by quartic reciprocity), and `χ` the character of `ZMod p` induced by `(·/ϖ)₄`. For an
integer `m` prime to `p`, `ν = -i m³` and every `n`, with `τ̂ = τ(χ)/√p`, `g̃ = g₄/√p` and
`ϖ/|ϖ| = ϖ/√p`:
`τ̂ (ϖ/√p)ⁿ (m/ϖ)₄ = -½ ∑_{c ∈ {ϖ, ϖ̄}} (g̃(ν, c) - i g̃(8ν, c)) (c/√p)ⁿ`. -/
theorem class_sum_first {p : ℕ} [hp : Fact p.Prime] {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hp8 : p % 8 = 5) (χ : MulChar (ZMod p) ℂ)
    (hχ : ∀ n : ℤ, χ n = qsym ⟨a, b⟩ n) (hpin : qsym ⟨a, b⟩ 2 = I)
    (hrec : qsym ⟨a, b⟩ a = I ^ ((p - 1) / 4 + 1)) {m : ℤ} (hm : ¬ (p : ℤ) ∣ m) (n : ℤ) :
    gaussSum χ ZMod.stdAddChar / (Real.sqrt p : ℂ) *
        ((((⟨a, b⟩ : GaussianInt)) : ℂ) / (Real.sqrt p : ℂ)) ^ n * qsym ⟨a, b⟩ m =
      -(1 / 2) *
        ((g4 ⟨a, b⟩ (⟨0, -1⟩ * m ^ 3) / (Real.sqrt p : ℂ) -
              I * (g4 ⟨a, b⟩ (8 * (⟨0, -1⟩ * m ^ 3)) / (Real.sqrt p : ℂ))) *
            ((((⟨a, b⟩ : GaussianInt)) : ℂ) / (Real.sqrt p : ℂ)) ^ n +
          (g4 ⟨a, -b⟩ (⟨0, -1⟩ * m ^ 3) / (Real.sqrt p : ℂ) -
              I * (g4 ⟨a, -b⟩ (8 * (⟨0, -1⟩ * m ^ 3)) / (Real.sqrt p : ℂ))) *
            ((((⟨a, -b⟩ : GaussianInt)) : ℂ) / (Real.sqrt p : ℂ)) ^ n) := by
  sorry

/-- **The second class-sum identity, for the actual Gauss sums.** Under the hypotheses of
`class_sum_first`, with `η(p) = (-1)^((p - 5)/8)`:
`η(p) Re(τ̂ (ϖ/√p)ⁿ) = (1/2i) ∑_{c ∈ {ϖ, ϖ̄}} g̃(1, c) (c/√p)ⁿ`. -/
theorem class_sum_second {p : ℕ} [hp : Fact p.Prime] {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hp8 : p % 8 = 5) (χ : MulChar (ZMod p) ℂ)
    (hχ : ∀ n : ℤ, χ n = qsym ⟨a, b⟩ n) (hpin : qsym ⟨a, b⟩ 2 = I)
    (hrec : qsym ⟨a, b⟩ a = I ^ ((p - 1) / 4 + 1)) (n : ℤ) :
    (((-1) ^ ((p - 5) / 8) *
        (gaussSum χ ZMod.stdAddChar / (Real.sqrt p : ℂ) *
          ((((⟨a, b⟩ : GaussianInt)) : ℂ) / (Real.sqrt p : ℂ)) ^ n).re : ℝ) : ℂ) =
      1 / (2 * I) *
        (g4 ⟨a, b⟩ 1 / (Real.sqrt p : ℂ) * ((((⟨a, b⟩ : GaussianInt)) : ℂ) / (Real.sqrt p : ℂ)) ^ n +
          g4 ⟨a, -b⟩ 1 / (Real.sqrt p : ℂ) *
            ((((⟨a, -b⟩ : GaussianInt)) : ℂ) / (Real.sqrt p : ℂ)) ^ n) := by
  sorry


/-- **The reciprocity value.** For `c = a + bi` with `a² + b² = p ≡ 5 (mod 8)` prime, `b` even and
`a ≡ 3 (mod 4)`: `(a/c)₄ = i^((p-1)/4 + 1)`. -/
theorem qsym_a_primary {p : ℕ} [hp : Fact p.Prime] {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p)
    (hp8 : p % 8 = 5) (hb : 2 ∣ b) (ha3 : a % 4 = 3) :
    qsym ⟨a, b⟩ a = I ^ ((p - 1) / 4 + 1) := by
  sorry

/-- **Theorem A, first identity, for primary `c`.** As `class_sum_first`, with the reciprocity value
`(a/c)₄ = i^((p-1)/4 + 1)` proved from `b` even and `a ≡ 3 (mod 4)`. -/
theorem class_sum_first_primary {p : ℕ} [hp : Fact p.Prime] {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hp8 : p % 8 = 5) (χ : MulChar (ZMod p) ℂ)
    (hχ : ∀ n : ℤ, χ n = qsym ⟨a, b⟩ n) (hpin : qsym ⟨a, b⟩ 2 = I)
    (hb : 2 ∣ b) (ha3 : a % 4 = 3) {m : ℤ} (hm : ¬ (p : ℤ) ∣ m) (n : ℤ) :
    gaussSum χ ZMod.stdAddChar / (Real.sqrt p : ℂ) *
        ((((⟨a, b⟩ : GaussianInt)) : ℂ) / (Real.sqrt p : ℂ)) ^ n * qsym ⟨a, b⟩ m =
      -(1 / 2) *
        ((g4 ⟨a, b⟩ (⟨0, -1⟩ * m ^ 3) / (Real.sqrt p : ℂ) -
              I * (g4 ⟨a, b⟩ (8 * (⟨0, -1⟩ * m ^ 3)) / (Real.sqrt p : ℂ))) *
            ((((⟨a, b⟩ : GaussianInt)) : ℂ) / (Real.sqrt p : ℂ)) ^ n +
          (g4 ⟨a, -b⟩ (⟨0, -1⟩ * m ^ 3) / (Real.sqrt p : ℂ) -
              I * (g4 ⟨a, -b⟩ (8 * (⟨0, -1⟩ * m ^ 3)) / (Real.sqrt p : ℂ))) *
            ((((⟨a, -b⟩ : GaussianInt)) : ℂ) / (Real.sqrt p : ℂ)) ^ n) := by
  sorry

/-- **Theorem A, second identity, for primary `c`.** As `class_sum_second`, with the reciprocity value
proved from `b` even and `a ≡ 3 (mod 4)`. -/
theorem class_sum_second_primary {p : ℕ} [hp : Fact p.Prime] {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hp8 : p % 8 = 5) (χ : MulChar (ZMod p) ℂ)
    (hχ : ∀ n : ℤ, χ n = qsym ⟨a, b⟩ n) (hpin : qsym ⟨a, b⟩ 2 = I)
    (hb : 2 ∣ b) (ha3 : a % 4 = 3) (n : ℤ) :
    (((-1) ^ ((p - 5) / 8) *
        (gaussSum χ ZMod.stdAddChar / (Real.sqrt p : ℂ) *
          ((((⟨a, b⟩ : GaussianInt)) : ℂ) / (Real.sqrt p : ℂ)) ^ n).re : ℝ) : ℂ) =
      1 / (2 * I) *
        (g4 ⟨a, b⟩ 1 / (Real.sqrt p : ℂ) * ((((⟨a, b⟩ : GaussianInt)) : ℂ) / (Real.sqrt p : ℂ)) ^ n +
          g4 ⟨a, -b⟩ 1 / (Real.sqrt p : ℂ) *
            ((((⟨a, -b⟩ : GaussianInt)) : ℂ) / (Real.sqrt p : ℂ)) ^ n) := by
  sorry

/-- **The Jacobi sum of the pinned character.** For `p ≡ 5 (mod 8)` and a quartic character `χ` of
`ZMod p` with `χ(2) = i`, the Jacobi sum `J(χ, χ)` is `a + bi` with `a² + b² = p`, it induces `χ`
(`χ(n) = (n/J)₄`), and `a ≡ 3 (mod 4)`, `b ≡ 6 (mod 8)`. -/
theorem jacobiSum_pinned {p : ℕ} [hp : Fact p.Prime] (hp8 : p % 8 = 5) (χ : MulChar (ZMod p) ℂ)
    (hχ4 : χ ^ 4 = 1) (hχ2 : χ 2 = I) :
    ∃ a b : ℤ, a ^ 2 + b ^ 2 = p ∧ jacobiSum χ χ = ((⟨a, b⟩ : GaussianInt) : ℂ) ∧
      (∀ n : ℤ, χ n = qsym ⟨a, b⟩ n) ∧ a % 4 = 3 ∧ b % 8 = 6 := by
  sorry

/-- **Item 1.** The Jacobi sum `J(χ, χ) = a + bi` of the pinned quartic character is a prime of norm
`p` that induces `χ`: `a² + b² = p` and `χ(n) = (n/J)₄` for every integer `n`. -/
theorem jacobiSum_induces {p : ℕ} [hp : Fact p.Prime] {a b : ℤ} (hp8 : p % 8 = 5) (χ : MulChar (ZMod p) ℂ) (hχ4 : χ ^ 4 = 1)
    (hχ2 : χ 2 = I) (hJ : jacobiSum χ χ = ((⟨a, b⟩ : GaussianInt) : ℂ)) :
    a ^ 2 + b ^ 2 = p ∧ ∀ n : ℤ, χ n = qsym ⟨a, b⟩ n := by
  sorry

/-- **Item 2.** `Re J(χ, χ) ≡ 3 (mod 4)`. -/
theorem jacobiSum_re_mod_four {p : ℕ} [hp : Fact p.Prime] {a b : ℤ} (hp8 : p % 8 = 5) (χ : MulChar (ZMod p) ℂ) (hχ4 : χ ^ 4 = 1)
    (hχ2 : χ 2 = I) (hJ : jacobiSum χ χ = ((⟨a, b⟩ : GaussianInt) : ℂ)) :
    a % 4 = 3 := by
  sorry

/-- **Item 3.** `Im J(χ, χ) ≡ 6 (mod 8)`. -/
theorem jacobiSum_im_mod_eight {p : ℕ} [hp : Fact p.Prime] {a b : ℤ} (hp8 : p % 8 = 5) (χ : MulChar (ZMod p) ℂ) (hχ4 : χ ^ 4 = 1)
    (hχ2 : χ 2 = I) (hJ : jacobiSum χ χ = ((⟨a, b⟩ : GaussianInt) : ℂ)) :
    b % 8 = 6 := by
  sorry

/-- **Theorem A, first identity, for the Jacobi sum.** For `p ≡ 5 (mod 8)`, `χ` quartic with
`χ(2) = i` and `J(χ, χ) = a + bi`: the first class-sum identity at `c = J`. -/
theorem class_sum_first_jacobi {p : ℕ} [hp : Fact p.Prime] {a b : ℤ} (hp8 : p % 8 = 5) (χ : MulChar (ZMod p) ℂ) (hχ4 : χ ^ 4 = 1)
    (hχ2 : χ 2 = I) (hJ : jacobiSum χ χ = ((⟨a, b⟩ : GaussianInt) : ℂ)) {m : ℤ} (hm : ¬ (p : ℤ) ∣ m) (n : ℤ) :
    gaussSum χ ZMod.stdAddChar / (Real.sqrt p : ℂ) *
        ((((⟨a, b⟩ : GaussianInt)) : ℂ) / (Real.sqrt p : ℂ)) ^ n * qsym ⟨a, b⟩ m =
      -(1 / 2) *
        ((g4 ⟨a, b⟩ (⟨0, -1⟩ * m ^ 3) / (Real.sqrt p : ℂ) -
              I * (g4 ⟨a, b⟩ (8 * (⟨0, -1⟩ * m ^ 3)) / (Real.sqrt p : ℂ))) *
            ((((⟨a, b⟩ : GaussianInt)) : ℂ) / (Real.sqrt p : ℂ)) ^ n +
          (g4 ⟨a, -b⟩ (⟨0, -1⟩ * m ^ 3) / (Real.sqrt p : ℂ) -
              I * (g4 ⟨a, -b⟩ (8 * (⟨0, -1⟩ * m ^ 3)) / (Real.sqrt p : ℂ))) *
            ((((⟨a, -b⟩ : GaussianInt)) : ℂ) / (Real.sqrt p : ℂ)) ^ n) := by
  sorry

/-- **Theorem A, second identity, for the Jacobi sum.** For `p ≡ 5 (mod 8)`, `χ` quartic with
`χ(2) = i` and `J(χ, χ) = a + bi`: the second class-sum identity at `c = J`. -/
theorem class_sum_second_jacobi {p : ℕ} [hp : Fact p.Prime] {a b : ℤ} (hp8 : p % 8 = 5) (χ : MulChar (ZMod p) ℂ) (hχ4 : χ ^ 4 = 1)
    (hχ2 : χ 2 = I) (hJ : jacobiSum χ χ = ((⟨a, b⟩ : GaussianInt) : ℂ)) (n : ℤ) :
    (((-1) ^ ((p - 5) / 8) *
        (gaussSum χ ZMod.stdAddChar / (Real.sqrt p : ℂ) *
          ((((⟨a, b⟩ : GaussianInt)) : ℂ) / (Real.sqrt p : ℂ)) ^ n).re : ℝ) : ℂ) =
      1 / (2 * I) *
        (g4 ⟨a, b⟩ 1 / (Real.sqrt p : ℂ) * ((((⟨a, b⟩ : GaussianInt)) : ℂ) / (Real.sqrt p : ℂ)) ^ n +
          g4 ⟨a, -b⟩ 1 / (Real.sqrt p : ℂ) *
            ((((⟨a, -b⟩ : GaussianInt)) : ℂ) / (Real.sqrt p : ℂ)) ^ n) := by
  sorry

/-- **The square of the normalized Gauss sum.** For `c = a + bi` primary (`b` even,
`a + b ≡ 1 (mod 4)`) of prime norm `p`: `(g₄(1, c)/√p)² = -c/√p`, that is `g̃(c)² = -c/|c|`. -/
theorem g4_sq {p : ℕ} [hp : Fact p.Prime] {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hb : 2 ∣ b)
    (hpa : (a + b) % 4 = 1) :
    (g4 ⟨a, b⟩ 1 / (Real.sqrt p : ℂ)) ^ 2 = -((((⟨a, b⟩ : GaussianInt)) : ℂ) / (Real.sqrt p : ℂ)) := by
  sorry

end QuarticGauss

/-! ## Quartic reciprocity and the sign of the Gauss sum (the files in `QuarticGauss/Reciprocity`)

These statements are copied from the development `Reciprocity`, whose files QuarticGauss includes. -/

namespace Reciprocity

/-- `i ∈ ℤ[i]`. -/
def gi : GaussianInt := ⟨0, 1⟩

/-- The exponent `(N(c) - 1)/4`. -/
def qexp (c : GaussianInt) : ℕ := (c.norm.toNat - 1) / 4

open Classical in
/-- The quartic residue symbol `(d/c)₄` with values in `ℤ[i]`. -/
def qres (c d : GaussianInt) : GaussianInt :=
  if c ∣ d then 0
  else if c ∣ d ^ qexp c - 1 then 1
  else if c ∣ d ^ qexp c - ⟨0, 1⟩ then ⟨0, 1⟩
  else if c ∣ d ^ qexp c + 1 then -1
  else if c ∣ d ^ qexp c + ⟨0, 1⟩ then ⟨0, -1⟩
  else 0

/-- `i^k` for an integer exponent. -/
def ipow (k : ℤ) : GaussianInt := gi ^ (k % 4).toNat

/-- `ϖ` is primary: `Im ϖ` even and `Re ϖ + Im ϖ ≡ 1 (mod 4)`. -/
def IsPrimary (ϖ : GaussianInt) : Prop := ϖ.im % 2 = 0 ∧ (ϖ.re + ϖ.im) % 4 = 1

/-- **Euler's criterion.** For `p = a² + b²` an odd prime, `ϖ = a + bi` divides
`d^((p-1)/4) - (d/ϖ)₄` for every `d`. -/
theorem qres_euler {p : ℕ} (hp : p.Prime) {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2)
    (d : GaussianInt) : (⟨a, b⟩ : GaussianInt) ∣ d ^ ((p - 1) / 4) - qres ⟨a, b⟩ d := by
  sorry

/-- **Multiplicativity.** For `p = a² + b²` an odd prime, `(dd'/ϖ)₄ = (d/ϖ)₄ (d'/ϖ)₄`. -/
theorem qres_mul {p : ℕ} (hp : p.Prime) {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2)
    (d d' : GaussianInt) : qres ⟨a, b⟩ (d * d') = qres ⟨a, b⟩ d * qres ⟨a, b⟩ d' := by
  sorry

/-- **The first supplement.** `(-1/ϖ)₄ = (-1)^((p-1)/4)`. -/
theorem qres_neg_one {p : ℕ} (hp : p.Prime) {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2) :
    qres ⟨a, b⟩ (-1) = (-1) ^ ((p - 1) / 4) := by
  sorry

/-- **The quartic character.** For `p = a² + b²` an odd prime with `b` even, `n ↦ (n/ϖ)₄` on `ℤ`
factors through a multiplicative character `χ` of `ZMod p`, and its Jacobi sum is `J(χ, χ) = ±ϖ`. -/
theorem jacobiSum_qchar {p : ℕ} [Fact p.Prime] {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2)
    (hb : 2 ∣ b) :
    ∃ χ : MulChar (ZMod p) GaussianInt, (∀ n : ℤ, χ n = qres ⟨a, b⟩ n) ∧
      (jacobiSum χ χ = (⟨a, b⟩ : GaussianInt) ∨ jacobiSum χ χ = -(⟨a, b⟩ : GaussianInt)) := by
  sorry

/-- **Rational quartic reciprocity, inert primes.** For `p = a² + b²` an odd prime with `b` even and
a prime `q ≡ 3 (mod 4)`, `q ≠ p`: `(q/ϖ)₄ (-1/ϖ)₄ = (ϖ/q)₄`. -/
theorem qres_inert {p : ℕ} (hp : p.Prime) {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2)
    (hb : 2 ∣ b) {q : ℕ} (hq : q.Prime) (hq3 : q % 4 = 3) (hqp : q ≠ p) :
    qres ⟨a, b⟩ (q : GaussianInt) * qres ⟨a, b⟩ (-1) = qres (q : GaussianInt) ⟨a, b⟩ := by
  sorry

/-- **Rational quartic reciprocity, split primes.** For `p = a² + b²` an odd prime with `b` even and
a prime `q = c² + d² ≡ 1 (mod 4)`, `q ≠ p`: `(q/ϖ)₄ = (ϖ/λ)₄ (ϖ/λ̄)₄` with `λ = c + di`. -/
theorem qres_split {p : ℕ} (hp : p.Prime) {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2)
    (hb : 2 ∣ b) {q : ℕ} (hq : q.Prime) (hq1 : q % 4 = 1) (hqp : q ≠ p) {c d : ℤ}
    (hcd : c ^ 2 + d ^ 2 = q) :
    qres ⟨a, b⟩ (q : GaussianInt) = qres ⟨c, d⟩ ⟨a, b⟩ * qres ⟨c, -d⟩ ⟨a, b⟩ := by
  sorry

/-- **Supplementary value of `(a/ϖ)₄`.** If `p = a² + b²` is an odd prime with `b` even and
`a ≡ 3 (mod 4)`, then `(a/ϖ)₄ = (-1)^((p-1)/4) i^((a²-1)/4)` for `ϖ = a + bi`. -/
theorem qres_a {p : ℕ} (hp : p.Prime) {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2)
    (hb : 2 ∣ b) (ha3 : a % 4 = 3) :
    qres ⟨a, b⟩ (a : GaussianInt) = (-1) ^ ((p - 1) / 4) * gi ^ ((a.natAbs ^ 2 - 1) / 4) := by
  sorry

/-- **Pinned form.** For `p ≡ 5 (mod 8)` and `a ≡ 3 (mod 4)`: `(a/ϖ)₄ = i^((p-1)/4 + 1)`. -/
theorem qres_a_pinned {p : ℕ} (hp : p.Prime) {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hp8 : p % 8 = 5)
    (hb : 2 ∣ b) (ha3 : a % 4 = 3) :
    qres ⟨a, b⟩ (a : GaussianInt) = gi ^ ((p - 1) / 4 + 1) := by
  sorry

/-- **The supplement for `1 + i`.** For `ϖ = a + bi` primary of odd prime norm:
`((1+i)/ϖ)₄ = i^((a - b - b² - 1)/4)`. -/
theorem qres_one_add_gi {p : ℕ} (hp : p.Prime) {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2)
    (hb : 2 ∣ b) (hpa : (a + b) % 4 = 1) :
    qres ⟨a, b⟩ (1 + gi) = ipow ((a - b - b ^ 2 - 1) / 4) := by
  sorry

/-- **The supplement for `2`.** For `ϖ = a + bi` primary of odd prime norm: `(2/ϖ)₄ = i^(ab/2)`. -/
theorem qres_two {p : ℕ} (hp : p.Prime) {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2)
    (hb : 2 ∣ b) (hpa : (a + b) % 4 = 1) :
    qres ⟨a, b⟩ 2 = ipow (a * b / 2) := by
  sorry

/-- **The quartic reciprocity law.** For distinct primary primes `ϖ`, `μ` of `ℤ[i]` (`Im` even,
`Re + Im ≡ 1 (mod 4)`): `(μ/ϖ)₄ = (ϖ/μ)₄ (-1)^(((N ϖ - 1)/4)((N μ - 1)/4))`. -/
theorem qres_reciprocity {ϖ μ : GaussianInt} (hϖ : Prime ϖ) (hμ : Prime μ) (pϖ : IsPrimary ϖ)
    (pμ : IsPrimary μ) (hne : ϖ ≠ μ) :
    qres ϖ μ = qres μ ϖ * (-1) ^ (((ϖ.norm.toNat - 1) / 4) * ((μ.norm.toNat - 1) / 4)) := by
  sorry

/-- **Gauss's theorem on the sign of the quadratic Gauss sum.** For an odd prime `p`:
`Σ_t (t/p) e(t/p) = √p` if `p ≡ 1 (mod 4)` and `i √p` if `p ≡ 3 (mod 4)`. -/
theorem gaussSum_quadraticChar {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ZMod.stdAddChar =
      if p % 4 = 1 then ((Real.sqrt p : ℝ) : ℂ) else Complex.I * (Real.sqrt p : ℝ) := by
  sorry

end Reciprocity
