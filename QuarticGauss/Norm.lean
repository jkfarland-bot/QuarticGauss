module

public import QuarticGauss.Dictionary

@[expose] public section

/-!
# The two normalizations: the value of `χ(a_J)`

For `p ≡ 5 (mod 8)` the Jacobi sum `J(χ, χ) = a + bi` is the primary prime above `p`, with
`a ≡ 3 (mod 4)` and `b ≡ 6 (mod 8)`. Quartic reciprocity gives `χ(a) = -i^{(a² - 1)/4}` (cited).
From that value:

* `Q_odd'`: `p = a² + b² ≡ 5 (mod 8)` and `Q = (p - 1)/4` is odd;
* `chi_a_eq'`: `-i^{(a² - 1)/4} = i^{Q + 1}`;
* `chi_a_value'`: `-i^{(a² - 1)/4}` is `1` if `a ≡ 3 (mod 8)` and `-1` if `a ≡ 7 (mod 8)`;
* `I_pow_Q'`: `i^Q = i η(p)` with `η(p) = (-1)^{(p - 5)/8}`.
-/

open Complex

noncomputable section

namespace QuarticGauss

lemma I_zpow_mod (k : ℤ) : I ^ k = I ^ (k % 4) := by
  conv_lhs => rw [← Int.emod_add_mul_ediv k 4]
  rw [zpow_add₀ I_ne_zero, zpow_mul, show I ^ (4 : ℤ) = 1 by norm_num, one_zpow, mul_one]

lemma I_zpow_of_mod {k : ℤ} {r : ℤ} (h : k % 4 = r) : I ^ k = I ^ r := by
  rw [I_zpow_mod, h]

lemma ab_form {a b : ℤ} (ha : a % 4 = 3) (hb : b % 8 = 6) :
    ∃ s t : ℤ, a = 4 * s + 3 ∧ b = 8 * t + 6 := ⟨a / 4, b / 8, by omega, by omega⟩

/-- `p = a² + b² ≡ 5 (mod 8)`, and `Q = (p - 1)/4` is odd. -/
theorem Q_odd' {a b : ℤ} (ha : a % 4 = 3) (hb : b % 8 = 6) :
    (a ^ 2 + b ^ 2) % 8 = 5 ∧ ((a ^ 2 + b ^ 2 - 1) / 4) % 2 = 1 := by
  obtain ⟨s, t, rfl, rfl⟩ := ab_form ha hb
  have e : (4 * s + 3) ^ 2 + (8 * t + 6) ^ 2 =
      8 * (2 * s ^ 2 + 3 * s + 8 * t ^ 2 + 12 * t + 5) + 5 := by ring
  have e2 : (4 * s + 3) ^ 2 + (8 * t + 6) ^ 2 - 1 =
      4 * (4 * s ^ 2 + 6 * s + 16 * t ^ 2 + 24 * t + 11) := by ring
  rw [e2, Int.mul_ediv_cancel_left _ (by norm_num), e]
  generalize s ^ 2 = u; generalize t ^ 2 = v
  constructor <;> omega

/-- `-i^{(a² - 1)/4} = i^{Q + 1}` with `Q = (a² + b² - 1)/4`. -/
theorem chi_a_eq' {a b : ℤ} (ha : a % 4 = 3) (hb : b % 8 = 6) :
    -I ^ ((a ^ 2 - 1) / 4) = I ^ ((a ^ 2 + b ^ 2 - 1) / 4 + 1) := by
  obtain ⟨s, t, rfl, rfl⟩ := ab_form ha hb
  rw [show (4 * s + 3) ^ 2 - 1 = 4 * (4 * s ^ 2 + 6 * s + 2) by ring,
    show (4 * s + 3) ^ 2 + (8 * t + 6) ^ 2 - 1 = 4 * (4 * s ^ 2 + 6 * s + 16 * t ^ 2 + 24 * t + 11)
      by ring]
  simp only [Int.mul_ediv_cancel_left _ (show (4 : ℤ) ≠ 0 by norm_num)]
  have hk : (4 * s ^ 2 + 6 * s + 16 * t ^ 2 + 24 * t + 11 + 1) % 4 =
      (4 * s ^ 2 + 6 * s + 2 + 2) % 4 := by
    generalize s ^ 2 = u; generalize t ^ 2 = v; omega
  have h2 : I ^ (4 * s ^ 2 + 6 * s + 16 * t ^ 2 + 24 * t + 11 + 1) =
      I ^ (4 * s ^ 2 + 6 * s + 2 + 2) := by
    rw [I_zpow_mod (4 * s ^ 2 + 6 * s + 16 * t ^ 2 + 24 * t + 11 + 1), hk, ← I_zpow_mod]
  rw [h2, zpow_add₀ I_ne_zero (4 * s ^ 2 + 6 * s + 2) 2, show I ^ (2 : ℤ) = -1 by norm_num]
  ring

/-- `-i^{(a² - 1)/4}` is `1` if `a ≡ 3 (mod 8)` and `-1` if `a ≡ 7 (mod 8)`. -/
theorem chi_a_value' {a : ℤ} (ha : a % 4 = 3) :
    (a % 8 = 3 → -I ^ ((a ^ 2 - 1) / 4) = 1) ∧ (a % 8 = 7 → -I ^ ((a ^ 2 - 1) / 4) = -1) := by
  obtain ⟨s, rfl⟩ : ∃ s, a = 4 * s + 3 := ⟨a / 4, by omega⟩
  rw [show (4 * s + 3) ^ 2 - 1 = 4 * (4 * s ^ 2 + 6 * s + 2) by ring,
    Int.mul_ediv_cancel_left _ (show (4 : ℤ) ≠ 0 by norm_num)]
  constructor
  · intro h
    obtain ⟨r, rfl⟩ : ∃ r, s = 2 * r := ⟨s / 2, by omega⟩
    rw [I_zpow_of_mod (r := 2) (by generalize (2 * r) ^ 2 = u; omega)]
    norm_num
  · intro h
    obtain ⟨r, rfl⟩ : ∃ r, s = 2 * r + 1 := ⟨s / 2, by omega⟩
    rw [I_zpow_of_mod (r := 0) (by
      rw [show 4 * (2 * r + 1) ^ 2 + 6 * (2 * r + 1) + 2 = 4 * (4 * r ^ 2 + 7 * r + 3) by ring]
      omega)]
    norm_num

/-- `i^Q = i η(p)`, `η(p) = (-1)^{(p - 5)/8}`, for `p ≡ 5 (mod 8)` and `Q = (p - 1)/4`. -/
theorem I_pow_Q' {p : ℤ} (hp : p % 8 = 5) : I ^ ((p - 1) / 4) = I * (-1) ^ ((p - 5) / 8) := by
  obtain ⟨k, rfl⟩ : ∃ k, p = 8 * k + 5 := ⟨p / 8, by omega⟩
  rw [show 8 * k + 5 - 1 = 4 * (2 * k + 1) by ring, show 8 * k + 5 - 5 = 8 * k by ring]
  simp only [Int.mul_ediv_cancel_left _ (show (4 : ℤ) ≠ 0 by norm_num),
    Int.mul_ediv_cancel_left _ (show (8 : ℤ) ≠ 0 by norm_num)]
  rw [zpow_add₀ I_ne_zero, zpow_mul, show I ^ (2 : ℤ) = -1 by norm_num, zpow_one, mul_comm]

end QuarticGauss
