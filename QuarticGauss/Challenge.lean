module

public import Mathlib

@[expose] public section

/-!
# Pinned quartic Gauss sums as class sums (statements)

This file is the statement surface for Lean's comparator. It imports only Mathlib. There are no
definitions; it states each result with `sorry`; `QuarticGauss/Solution.lean` proves every statement
with the same name and type, using the development in `QuarticGauss/`. Comparator checks the
theorems listed in `comparator.json` against the development.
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

/-- **The dictionary'.** For `2a` a unit modulo `p`,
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

end QuarticGauss
