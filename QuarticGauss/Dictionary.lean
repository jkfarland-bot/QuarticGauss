module

public import Mathlib

@[expose] public section

/-!
# Quartic Gauss sums at split primes as Dirichlet Gauss sums

Let `c = a + bi` be a primary prime of `Z[i]` of degree one, of norm `p = a² + b²`. The rational
integers represent the residues modulo `c`, and for a rational `d`,
`ẽ(d/c) = e(d/c + conj(d/c)) = e(2ad/p)`. So
`g₄(c) = ∑_{x mod p} χ(x) e(2ax/p)` with `χ = (·/c)₄` restricted to `Z/pZ`, and
`g₄(c) = conj(χ(2a)) τ(χ)`.

* `trace_div'`: `d/c + conj(d/c) = 2ad/(a² + b²)`.
* `etilde_eq'`: `e(2ad/p)`, the standard additive character of `ZMod p` at `2ad`, is
  `exp(2πi (d/c + conj(d/c)))`.
* `dictionary'`: `∑_x χ(x) ψ(2a x) = conj(χ(2a)) τ(χ, ψ)` for `2a ≢ 0 (mod p)`.
* `dictionary_pinned'`: if `χ(2) = i`, then `τ(χ, ψ) = i χ(a) ∑_x χ(x) ψ(2a x)`.
-/

open Complex ComplexConjugate Real

noncomputable section

namespace QuarticGauss

/-- `d/c + conj(d/c) = 2ad/(a² + b²)` for `c = a + bi` and real `d`. -/
theorem trace_div' (a b d : ℝ) (h : a ^ 2 + b ^ 2 ≠ 0) :
    (d : ℂ) / (a + b * I) + conj ((d : ℂ) / (a + b * I)) = ((2 * a * d / (a ^ 2 + b ^ 2) : ℝ) : ℂ) := by
  have hc : ((a : ℂ) + b * I) ≠ 0 := by
    intro h0
    have h1 := congrArg Complex.re h0
    have h2 := congrArg Complex.im h0
    simp at h1 h2
    exact h (by rw [h1, h2]; ring)
  have hc' : ((a : ℂ) - b * I) ≠ 0 := by
    intro h0
    have h1 := congrArg Complex.re h0
    have h2 := congrArg Complex.im h0
    simp at h1 h2
    exact h (by rw [h1, h2]; ring)
  have hn : ((a : ℂ) ^ 2 + b ^ 2) ≠ 0 := by exact_mod_cast h
  rw [map_div₀, Complex.conj_ofReal, map_add, Complex.conj_ofReal, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  push_cast
  rw [div_add_div _ _ hc (by simpa [sub_eq_add_neg] using hc'), div_eq_div_iff (mul_ne_zero hc
    (by simpa [sub_eq_add_neg] using hc')) hn]
  ring_nf
  rw [I_sq]; ring

/-- The standard additive character of `ZMod p` at `2ad` is `exp(2πi (d/c + conj(d/c)))`, that
is `ẽ(d/c)`. -/
theorem etilde_eq' (p : ℕ) [NeZero p] (a b d : ℤ) (hp : a ^ 2 + b ^ 2 = p) :
    (ZMod.stdAddChar (((2 * a * d : ℤ)) : ZMod p) : ℂ) =
      Complex.exp (2 * π * I * ((d : ℂ) / (a + b * I) + conj ((d : ℂ) / (a + b * I)))) := by
  have hp0 : ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) ≠ 0 := by
    have : ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) = (p : ℝ) := by exact_mod_cast hp
    rw [this]; exact_mod_cast NeZero.ne p
  have h := trace_div' (a : ℝ) (b : ℝ) (d : ℝ) hp0
  push_cast at h
  rw [h, ZMod.stdAddChar_apply, ZMod.toCircle_intCast]
  have : ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) = (p : ℝ) := by exact_mod_cast hp
  congr 1
  push_cast
  rw [show ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) = (p : ℂ) by exact_mod_cast hp]
  ring

/-- **The dictionary'.** For `2a` a unit modulo `p`,
`∑_x χ(x) ψ(2a x) = conj(χ(2a)) τ(χ, ψ)`. -/
theorem dictionary' {p : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) (ψ : AddChar (ZMod p) ℂ)
    (a : ZMod p) (ha : 2 * a ≠ 0) :
    ∑ x : ZMod p, χ x * ψ (2 * a * x) = conj (χ (2 * a)) * gaussSum χ ψ := by
  have hu : IsUnit (2 * a) := Ne.isUnit ha
  have h := gaussSum_mulShift_eq χ ψ hu.unit
  rw [gaussSum] at h
  simp only [AddChar.mulShift_apply, IsUnit.unit_spec] at h
  rw [h, ← MulChar.star_apply']
  rfl

/-- **The pinned form.** If `χ(2) = i` and `2a` is a unit modulo `p`, then
`τ(χ, ψ) = i χ(a) ∑_x χ(x) ψ(2a x)`. -/
theorem dictionary_pinned' {p : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ)
    (ψ : AddChar (ZMod p) ℂ) (a : ZMod p) (ha : 2 * a ≠ 0) (h2 : χ 2 = I) :
    gaussSum χ ψ = I * χ a * ∑ x : ZMod p, χ x * ψ (2 * a * x) := by
  rw [dictionary' χ ψ a ha]
  have h0 : a ≠ 0 := by rintro rfl; exact ha (mul_zero _)
  have hn : χ a * conj (χ a) = 1 := by
    show χ a * star (χ a) = 1
    rw [MulChar.star_apply', MulChar.inv_apply', ← map_mul, mul_inv_cancel₀ h0, map_one]
  rw [map_mul, h2, map_mul, Complex.conj_I]
  linear_combination (-gaussSum χ ψ) * hn + (χ a * conj (χ a) * gaussSum χ ψ) * I_sq
