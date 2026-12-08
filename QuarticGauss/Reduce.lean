module

public import QuarticGauss.Norm

@[expose] public section

/-!
# The pinned Gauss sums as class sums

Let `ϖ = a + bi` be the primary prime above `p ≡ 5 (mod 8)` given by the Jacobi sum, `Q = (p - 1)/4`
(odd), `u = ϖ/|ϖ| = Ĵ`, and `τ = τ(χ)/√p` with `χ(2) = i`. Write `g(ν, c)` for `g̃₄(ν, c)`, and
`ν_b = -ib³` for an odd `b` prime to `p`, with `χ_b = χ(b)`. The facts used, each a hypothesis:

* the pinned dictionary' with `χ(a) = i^{Q+1}`: `τ = i · i^{Q+1} g(1, ϖ)`;
* the twist rule `g(mν, c) = conj((m/c)₄) g(ν, c)` at `m = -i, b³, 8, -1`, with the symbols
  `(-i/ϖ)₄ = (-1)^Q i^Q`, `(b³/ϖ)₄ = χ_b³`, `(8/ϖ)₄ = i³`, `(8/ϖ̄)₄ = (-i)³`, `(-1/ϖ)₄ = (-1)^Q`;
* conjugation `g(ν, ϖ̄) = conj(g(-ν̄, ϖ))`, with `-conj(ν_b) = ν_b`.

Then (VIII, Lemma reduce):

* `reduce_first'`: `τ Ĵⁿ χ_b = -½ ∑_{c ∈ {ϖ, ϖ̄}} (g(ν_b, c) - i g(8ν_b, c)) (c/|c|)ⁿ`;
* `reduce_second'`: with `Q = 2k + 1`, `η(p) = (-1)^k`,
  `η(p) Re(τ Ĵⁿ) = (1/2i) ∑_{c ∈ {ϖ, ϖ̄}} g(1, c) (c/|c|)ⁿ`.
-/

open Complex ComplexConjugate

noncomputable section

namespace QuarticGauss

lemma I_pow_two_mul (k : ℕ) : I ^ (2 * k) = (-1) ^ k := by rw [pow_mul, I_sq]

/-- **The first class-sum identity.** -/
theorem reduce_first' (k : ℕ) (n : ℤ) (τ u χb g1 gmi gν g8 gνb g8b : ℂ)
    (hχ : χb ^ 4 = 1)
    (hdict : τ = I * I ^ (2 * k + 1 + 1) * g1)
    (htw1 : gmi = conj ((-1) ^ (2 * k + 1) * I ^ (2 * k + 1)) * g1)
    (htw2 : gν = conj (χb ^ 3) * gmi)
    (htw3 : g8 = conj (I ^ 3) * gν)
    (hbar : gνb = conj gν)
    (htw4 : g8b = conj ((-I) ^ 3) * gνb) :
    τ * u ^ n * χb = -(1 / 2) * ((gν - I * g8) * u ^ n + (gνb - I * g8b) * conj u ^ n) := by
  have hn : ‖χb‖ = 1 := by
    have h : ‖χb‖ ^ 4 = 1 := by rw [← norm_pow, hχ, norm_one]
    have h0 := norm_nonneg χb
    nlinarith [sq_nonneg (‖χb‖ - 1), sq_nonneg (‖χb‖ + 1), sq_nonneg (‖χb‖ ^ 2 - 1)]
  have hcχ : conj χb * χb = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
  have hc3 : conj (χb ^ 3) = χb := by
    rw [map_pow]
    have : conj χb = χb ^ 3 := by
      have h : conj χb * χb * χb ^ 3 = 1 * χb ^ 3 := by rw [hcχ]
      rw [one_mul, mul_assoc, ← pow_succ', hχ, mul_one] at h
      exact h
    rw [this, ← pow_mul, show 3 * 3 = 4 * 2 + 1 by norm_num, pow_add, pow_mul, hχ]; ring
  have hI3 : conj (I ^ 3) = I := by
    rw [map_pow, conj_I]; ring_nf; rw [show I ^ 3 = I ^ 2 * I by ring, I_sq]; ring
  have hmI3 : conj ((-I) ^ 3) = -I := by
    rw [map_pow, map_neg, conj_I, neg_neg, show I ^ 3 = I ^ 2 * I by ring, I_sq]; ring
  have hsym : conj ((-1) ^ (2 * k + 1) * I ^ (2 * k + 1)) = (-1) ^ k * I := by
    rw [map_mul, map_pow, map_pow, map_neg, map_one, conj_I, pow_succ, pow_succ,
      pow_mul, pow_mul (-I)]
    simp only [neg_sq, I_sq, one_pow]; ring
  have hτ : τ = -gmi := by
    rw [hdict, htw1, hsym, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, I_pow_two_mul, pow_succ]
    ring_nf
  rw [htw4, hmI3, hbar, htw3, hI3, htw2, hc3, hτ]
  ring_nf; rw [I_sq]; ring

/-- **The second class-sum identity.** With `Q = 2k + 1` and `η(p) = (-1)^k`. -/
theorem reduce_second' (k : ℕ) (n : ℤ) (τ u g1 gm1 g1b : ℂ)
    (hdict : τ = I * I ^ (2 * k + 1 + 1) * g1)
    (htw : gm1 = conj ((-1) ^ (2 * k + 1)) * g1)
    (hbar : g1b = conj gm1) :
    (((-1) ^ k * (τ * u ^ n).re : ℝ) : ℂ) = 1 / (2 * I) * (g1 * u ^ n + g1b * conj u ^ n) := by
  have hg1 : g1 = I * (-1) ^ k * τ := by
    rw [hdict, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, I_pow_two_mul, pow_succ]
    ring_nf
    rw [mul_comm k 2, pow_mul]; norm_num
  have hm : conj ((-1 : ℂ) ^ (2 * k + 1)) = -1 := by
    rw [map_pow, map_neg, map_one, pow_succ, pow_mul]; norm_num
  rw [hbar, htw, hm, hg1]
  push_cast
  rw [Complex.re_eq_add_conj]
  simp only [map_mul, map_neg, map_one, map_pow, conj_I, map_zpow₀]
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  field_simp

end QuarticGauss
