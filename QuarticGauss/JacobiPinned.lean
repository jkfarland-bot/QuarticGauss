module

public import QuarticGauss.Bridge

@[expose] public section

/-!
# The Jacobi sum of the pinned quartic character

For `p ≡ 5 (mod 8)` and a quartic character `χ` of `ZMod p` with `χ(2) = i`, the Jacobi sum
`J = J(χ, χ) = a + bi` is the prime of `ℤ[i]` above `p` that induces `χ`, with `a ≡ 3 (mod 4)` and
`b ≡ 6 (mod 8)`. Steps: `χ` is induced by a prime `π` of degree one or by its conjugate; `J = ±π`
(Reciprocity); `J ≡ 1 (mod 2 + 2i)` by pairing `t` with `1 - t`; and `(2/J)₄ = i^(ab/2) = i`.
-/

noncomputable section

open Complex Finset Reciprocity

namespace QuarticGauss

theorem one_add_gi_dvd_gi_pow_sub_one (n : ℕ) : (⟨1, 1⟩ : GaussianInt) ∣ gi ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, show gi ^ n * gi - 1 = gi * (gi ^ n - 1) + (gi - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_right ih _) ⟨gi, by decide⟩

/-- **`J ≡ 1 (mod 2 + 2i)`** when `χ(2) = i` and `p ≡ 5 (mod 8)`. -/
theorem jacobiSum_sub_one_dvd {p : ℕ} [hp : Fact p.Prime] {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p)
    (hp8 : p % 8 = 5) {χ : MulChar (ZMod p) GaussianInt} (hχ : ∀ n : ℤ, χ n = qres ⟨a, b⟩ n)
    (h2 : χ 2 = gi) : (⟨2, 2⟩ : GaussianInt) ∣ jacobiSum χ χ - 1 := by
  classical
  have hp2 : p ≠ 2 := by omega
  set I8 := Ideal.span {(⟨2, 2⟩ : GaussianInt)}
  set mk := Ideal.Quotient.mk I8
  have h2z : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  set h : ZMod p := (2 : ZMod p)⁻¹
  have h2h : (2 : ZMod p) * h = 1 := mul_inv_cancel₀ h2z
  have hh : 1 - h = h := by linear_combination -h2h
  have hh0 : h ≠ 0 := inv_ne_zero h2z
  have hh1 : h ≠ 1 := fun e => by
    rw [e, mul_one] at h2h
    have : (1 : ZMod p) = 0 := by linear_combination h2h
    exact one_ne_zero this
  have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
  set F : ZMod p → GaussianInt := fun x => χ x * χ (1 - x)
  set S := ((univ.erase h).erase 0).erase 1
  have memS : ∀ x, x ∈ S ↔ x ≠ 1 ∧ x ≠ 0 ∧ x ≠ h := fun x => by simp [S]
  have hunit : ∀ x ∈ S, ∃ k : ℕ, F x = gi ^ k := by
    intro x hx
    obtain ⟨hx1, hx0, -⟩ := (memS x).mp hx
    obtain ⟨k, hk⟩ := chi_eq_pow hab hp2 hχ hx0
    obtain ⟨j, hj⟩ := chi_eq_pow hab hp2 hχ (sub_ne_zero.mpr (Ne.symm hx1))
    exact ⟨k + j, by simp only [F, hk, hj, pow_add]⟩
  have hmk8 : ∀ z : GaussianInt, (⟨2, 2⟩ : GaussianInt) ∣ z → mk z = 0 := fun z hz =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hz)
  have hsum : ∑ x ∈ S, mk (F x - 1) = 0 := by
    refine Finset.sum_involution (fun x _ => 1 - x) ?_ ?_ ?_ ?_
    · intro x hx
      have e : F (1 - x) = F x := by simp only [F, sub_sub_cancel]; ring
      rw [e, ← map_add]
      apply hmk8
      obtain ⟨k, hk⟩ := hunit x hx
      obtain ⟨c, hc⟩ := one_add_gi_dvd_gi_pow_sub_one k
      exact ⟨c, by rw [hk, show gi ^ k - 1 + (gi ^ k - 1) = 2 * (gi ^ k - 1) by ring, hc]; ext <;> simp <;> ring⟩
    · intro x hx _ hne
      apply ((memS x).mp hx).2.2
      have : (2 : ZMod p) * x = 1 := by linear_combination -hne
      exact eq_inv_of_mul_eq_one_right this
    · intro x hx
      obtain ⟨hx1, hx0, hxh⟩ := (memS x).mp hx
      refine (memS _).mpr ⟨fun e => hx0 (by linear_combination -e), fun e => hx1 (by linear_combination -e),
        fun e => hxh (by linear_combination -e + hh)⟩
    · intro x _
      ring
  have hcard : S.card = p - 3 := by
    simp only [S]
    rw [card_erase_of_mem (by simp [hh1.symm, h01.symm]), card_erase_of_mem (by simp [hh0.symm]),
      card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    omega
  have hJ : jacobiSum χ χ = F h + F 0 + F 1 + ∑ x ∈ S, F x := by
    unfold jacobiSum
    rw [← add_sum_erase _ _ (mem_univ h), ← add_sum_erase _ _ (mem_erase.mpr ⟨Ne.symm hh0, mem_univ _⟩),
      ← add_sum_erase _ _ (mem_erase.mpr ⟨Ne.symm h01, mem_erase.mpr ⟨Ne.symm hh1, mem_univ _⟩⟩)]
    simp only [F]
    ring
  have hF0 : F 0 = 0 := by simp [F, MulChar.map_zero]
  have hF1 : F 1 = 0 := by simp [F, MulChar.map_zero]
  have hχh : χ h = gi ^ 3 := by
    have e : χ h * χ 2 = 1 := by rw [← map_mul, mul_comm, h2h, map_one]
    rw [h2] at e
    calc χ h = χ h * (gi * gi ^ 3) := by rw [show gi * gi ^ 3 = 1 by decide, mul_one]
      _ = (χ h * gi) * gi ^ 3 := by ring
      _ = gi ^ 3 := by rw [e, one_mul]
  have hFh : F h = -1 := by simp only [F, hh, hχh]; decide
  have hSF : ∑ x ∈ S, F x = ∑ x ∈ S, (F x - 1) + ((p - 3 : ℕ) : GaussianInt) := by
    rw [sum_sub_distrib, sum_const, hcard, nsmul_eq_mul, mul_one]; ring
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, hJ, hF0, hF1, hFh, hSF]
  have e8 : (⟨2, 2⟩ : GaussianInt) ∣ ((p - 5 : ℕ) : GaussianInt) := by
    obtain ⟨k, hk⟩ : ∃ k, p - 5 = 8 * k := ⟨(p - 5) / 8, by omega⟩
    exact ⟨⟨2, -2⟩ * k, by rw [hk]; push_cast; ext <;> (simp; try ring)⟩
  have e : -1 + 0 + 0 + (∑ x ∈ S, (F x - 1) + ((p - 3 : ℕ) : GaussianInt)) - 1 =
      ∑ x ∈ S, (F x - 1) + ((p - 5 : ℕ) : GaussianInt) := by
    rw [show p - 3 = p - 5 + 2 by omega]; push_cast; ring
  rw [e, map_add, map_sum, hsum, zero_add, hmk8 _ e8]

/-- **`J ≡ p - 3 + χ(1/2)² (mod 2 + 2i)`**, by pairing `t` with `1 - t`. -/
theorem jacobiSum_congr {p : ℕ} [hp : Fact p.Prime] {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p)
    (hp2 : p ≠ 2) {χ : MulChar (ZMod p) GaussianInt} (hχ : ∀ n : ℤ, χ n = qres ⟨a, b⟩ n) :
    (⟨2, 2⟩ : GaussianInt) ∣ jacobiSum χ χ - (((p - 3 : ℕ) : GaussianInt) + χ ((2 : ZMod p)⁻¹) ^ 2) := by
  classical
  set I8 := Ideal.span {(⟨2, 2⟩ : GaussianInt)}
  set mk := Ideal.Quotient.mk I8
  have h2z : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  set h : ZMod p := (2 : ZMod p)⁻¹
  have h2h : (2 : ZMod p) * h = 1 := mul_inv_cancel₀ h2z
  have hh : 1 - h = h := by linear_combination -h2h
  have hh0 : h ≠ 0 := inv_ne_zero h2z
  have hh1 : h ≠ 1 := fun e => by
    rw [e, mul_one] at h2h
    have : (1 : ZMod p) = 0 := by linear_combination h2h
    exact one_ne_zero this
  have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
  set F : ZMod p → GaussianInt := fun x => χ x * χ (1 - x)
  set S := ((univ.erase h).erase 0).erase 1
  have memS : ∀ x, x ∈ S ↔ x ≠ 1 ∧ x ≠ 0 ∧ x ≠ h := fun x => by simp [S]
  have hunit : ∀ x ∈ S, ∃ k : ℕ, F x = gi ^ k := by
    intro x hx
    obtain ⟨hx1, hx0, -⟩ := (memS x).mp hx
    obtain ⟨k, hk⟩ := chi_eq_pow hab hp2 hχ hx0
    obtain ⟨j, hj⟩ := chi_eq_pow hab hp2 hχ (sub_ne_zero.mpr (Ne.symm hx1))
    exact ⟨k + j, by simp only [F, hk, hj, pow_add]⟩
  have hmk8 : ∀ z : GaussianInt, (⟨2, 2⟩ : GaussianInt) ∣ z → mk z = 0 := fun z hz =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hz)
  have hsum : ∑ x ∈ S, mk (F x - 1) = 0 := by
    refine Finset.sum_involution (fun x _ => 1 - x) ?_ ?_ ?_ ?_
    · intro x hx
      have e : F (1 - x) = F x := by simp only [F, sub_sub_cancel]; ring
      rw [e, ← map_add]
      apply hmk8
      obtain ⟨k, hk⟩ := hunit x hx
      obtain ⟨c, hc⟩ := one_add_gi_dvd_gi_pow_sub_one k
      exact ⟨c, by rw [hk, show gi ^ k - 1 + (gi ^ k - 1) = 2 * (gi ^ k - 1) by ring, hc]; ext <;> simp <;> ring⟩
    · intro x hx _ hne
      apply ((memS x).mp hx).2.2
      have : (2 : ZMod p) * x = 1 := by linear_combination -hne
      exact eq_inv_of_mul_eq_one_right this
    · intro x hx
      obtain ⟨hx1, hx0, hxh⟩ := (memS x).mp hx
      refine (memS _).mpr ⟨fun e => hx0 (by linear_combination -e), fun e => hx1 (by linear_combination -e),
        fun e => hxh (by linear_combination -e + hh)⟩
    · intro x _
      ring
  have hcard : S.card = p - 3 := by
    simp only [S]
    rw [card_erase_of_mem (by simp [hh1.symm, h01.symm]), card_erase_of_mem (by simp [hh0.symm]),
      card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    omega
  have hJ : jacobiSum χ χ = F h + F 0 + F 1 + ∑ x ∈ S, F x := by
    unfold jacobiSum
    rw [← add_sum_erase _ _ (mem_univ h), ← add_sum_erase _ _ (mem_erase.mpr ⟨Ne.symm hh0, mem_univ _⟩),
      ← add_sum_erase _ _ (mem_erase.mpr ⟨Ne.symm h01, mem_erase.mpr ⟨Ne.symm hh1, mem_univ _⟩⟩)]
    simp only [F]
    ring
  have hF0 : F 0 = 0 := by simp [F, MulChar.map_zero]
  have hF1 : F 1 = 0 := by simp [F, MulChar.map_zero]
  have hFh : F h = χ h ^ 2 := by simp only [F, hh, sq]
  have hSF : ∑ x ∈ S, F x = ∑ x ∈ S, (F x - 1) + ((p - 3 : ℕ) : GaussianInt) := by
    rw [sum_sub_distrib, sum_const, hcard, nsmul_eq_mul, mul_one]; ring
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, hJ, hF0, hF1, hFh, hSF]
  rw [show χ h ^ 2 + 0 + 0 + (∑ x ∈ S, (F x - 1) + ((p - 3 : ℕ) : GaussianInt)) -
      (((p - 3 : ℕ) : GaussianInt) + χ h ^ 2) = ∑ x ∈ S, (F x - 1) by ring, map_sum, hsum]

theorem I_ne_one' : I ≠ 1 := fun h => by simpa using congrArg Complex.im h

theorem I_ne_neg_one' : I ≠ -1 := fun h => by simpa using congrArg Complex.im h

theorem toComplex_gi : GaussianInt.toComplex gi = I := by
  simp [Reciprocity.gi, GaussianInt.toComplex_def]

theorem fourth_roots {v : ℂ} (hv : v ^ 4 = 1) : v = 1 ∨ v = -1 ∨ v = I ∨ v = -I := by
  have h : (v - 1) * (v + 1) * (v - I) * (v + I) = 0 := by
    have e : (v - 1) * (v + 1) * (v - I) * (v + I) = v ^ 4 - 1 := by ring_nf; rw [I_sq]; ring
    rw [e, hv, sub_self]
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · left; exact sub_eq_zero.mp h
      · right; left; exact eq_neg_of_add_eq_zero_left h
    · right; right; left; exact sub_eq_zero.mp h
  · right; right; right; exact eq_neg_of_add_eq_zero_left h

theorem gi_pow_sq_eq (m : ℕ) : (gi ^ m) ^ 2 = 1 ∨ (gi ^ m) ^ 2 = -1 := by
  rw [← pow_mul, gi_pow_mod]
  have : (m * 2) % 4 = 0 ∨ (m * 2) % 4 = 2 := by omega
  rcases this with h | h <;> rw [h] <;> decide

set_option linter.unusedTactic false in
/-- A quartic character of `ZMod p` with `χ(2) = i` is induced by a prime `a + bi` with `b` even. -/
theorem exists_inducing {p : ℕ} [hp : Fact p.Prime] (hp8 : p % 8 = 5) (χ : MulChar (ZMod p) ℂ)
    (hχ4 : χ ^ 4 = 1) (hχ2 : χ 2 = I) :
    ∃ a b : ℤ, a ^ 2 + b ^ 2 = p ∧ 2 ∣ b ∧ ∃ χ₁ : MulChar (ZMod p) GaussianInt,
      (∀ n : ℤ, χ₁ n = qres ⟨a, b⟩ n) ∧ χ = χ₁.ringHomComp GaussianInt.toComplex := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨x, y, hxy⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  obtain ⟨a, b, hab, hb⟩ : ∃ a b : ℤ, a ^ 2 + b ^ 2 = p ∧ 2 ∣ b := by
    rcases Nat.even_or_odd y with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨x, y, by exact_mod_cast hxy, ⟨k, by push_cast [hk]; ring⟩⟩
    · have hx : Even x := by
        rcases Nat.even_or_odd x with hx | ⟨j, hj⟩
        · exact hx
        · exfalso; subst hk hj; have : p % 2 = 0 := by rw [← hxy]; ring_nf; omega
          omega
      obtain ⟨j, hj⟩ := hx
      exact ⟨y, x, by rw [← hxy]; push_cast; ring, ⟨j, by push_cast [hj]; ring⟩⟩
  obtain ⟨χ₁, hχ₁⟩ := exists_chi hab hp2
  set ψ := χ₁.ringHomComp GaussianInt.toComplex
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hg0 : (g : ZMod p) ≠ 0 := g.ne_zero
  obtain ⟨k, hk⟩ := chi_eq_pow hab hp2 hχ₁ hg0
  have hkodd : k % 2 = 1 := by
    by_contra hk2
    apply chi_sq_ne_one hab hp2 hχ₁
    rw [MulChar.eq_iff hg, MulChar.pow_apply_coe, hk, MulChar.one_apply_coe, ← pow_mul, gi_pow_mod]
    rw [show k * 2 % 4 = 0 by omega]; rfl
  have hu : ψ g = I ∨ ψ g = -I := by
    simp only [ψ, MulChar.ringHomComp_apply, hk, map_pow, toComplex_gi]
    rcases (by omega : k % 4 = 1 ∨ k % 4 = 3) with h | h
    · left; rw [← Nat.div_add_mod k 4, pow_add, pow_mul, I_pow_four, one_pow, one_mul, h, pow_one]
    · right; rw [← Nat.div_add_mod k 4, pow_add, pow_mul, I_pow_four, one_pow, one_mul, h]
      rw [pow_succ, I_sq]; ring
  have hv : χ g ^ 4 = 1 := by
    have := congrArg (fun φ : MulChar (ZMod p) ℂ => φ g) hχ4
    simpa [MulChar.pow_apply_coe] using this
  have h2z : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  obtain ⟨m, hm⟩ := chi_eq_pow hab hp2 hχ₁ h2z
  have hψ2 : (ψ 2) ^ 2 = 1 ∨ (ψ 2) ^ 2 = -1 := by
    simp only [ψ, MulChar.ringHomComp_apply, hm]
    rcases gi_pow_sq_eq m with h | h
    · left; rw [← map_pow, h, map_one]
    · right; rw [← map_pow, h, map_neg, map_one]
  have key : χ = 1 ∨ χ = ψ ^ 2 ∨ χ = ψ ∨ χ = ψ ^ 3 := by
    rcases fourth_roots hv with h | h | h | h <;> rcases hu with h' | h'
    all_goals first
      | (left; rw [MulChar.eq_iff hg, MulChar.one_apply_coe]; exact h; done)
      | (right; left; rw [MulChar.eq_iff hg, MulChar.pow_apply_coe, h, h']; ring_nf; rw [I_sq]; done)
      | (right; left; rw [MulChar.eq_iff hg, MulChar.pow_apply_coe, h, h']; ring_nf; rw [I_sq]; ring; done)
      | (right; right; left; rw [MulChar.eq_iff hg, h, h']; done)
      | (right; right; right; rw [MulChar.eq_iff hg, MulChar.pow_apply_coe, h, h'];
          first | linear_combination I * I_sq | linear_combination (-I) * I_sq)
  have hu2 : IsUnit (2 : ZMod p) := isUnit_iff_ne_zero.mpr h2z
  rcases key with h | h | h | h
  · exfalso; rw [h, MulChar.one_apply hu2] at hχ2; exact I_ne_one' hχ2.symm
  · exfalso
    have e : χ 2 = (ψ 2) ^ 2 := by rw [h, MulChar.pow_apply' _ two_ne_zero]
    rw [hχ2] at e
    rcases hψ2 with h' | h'
    · exact I_ne_one' (e.trans h')
    · exact I_ne_neg_one' (e.trans h')
  · exact ⟨a, b, hab, hb, χ₁, hχ₁, h⟩
  · refine ⟨a, -b, hab_star hab, dvd_neg.mpr hb, χ₁ ^ 3, fun n => ?_, by rw [h, MulChar.ringHomComp_pow]⟩
    rw [MulChar.pow_apply' _ (by norm_num), hχ₁]
    have hs : star (n : GaussianInt) = n := by ext <;> simp
    rw [← hs, qres_star hab hp2, hs]
    by_cases hn : ((n : ℤ) : ZMod p) = 0
    · have : χ₁ n = 0 := by rw [hn, MulChar.map_zero]
      rw [← hχ₁, this]; simp
    · obtain ⟨j, hj⟩ := chi_eq_pow hab hp2 hχ₁ hn
      rw [← hχ₁, hj, star_pow, show star gi = gi ^ 3 by decide, ← pow_mul, ← pow_mul, mul_comm]

theorem pinned_arith {a b : ℤ} (hb : 2 ∣ b) (hpa : (a + b) % 4 = 1) (h : (a * b / 2) % 4 = 1) :
    a % 4 = 3 ∧ b % 8 = 6 := by
  obtain ⟨w, rfl⟩ := hb
  rw [show a * (2 * w) = 2 * (a * w) by ring, Int.mul_ediv_cancel_left _ two_ne_zero, Int.mul_emod] at h
  have ha : a % 4 = 1 ∨ a % 4 = 3 := by omega
  have hw : w % 4 = 0 ∨ w % 4 = 1 ∨ w % 4 = 2 ∨ w % 4 = 3 := by omega
  rcases ha with ha | ha <;> rcases hw with hw | hw | hw | hw <;> rw [ha, hw] at h <;> norm_num at h <;>
    omega

theorem ipow_eq_gi {k : ℤ} (h : ipow k = gi) : k % 4 = 1 := by
  unfold ipow at h
  have : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases this with e | e | e | e <;> rw [e] at h <;> first | omega | exact absurd h (by decide)

/-- **The Jacobi sum of the pinned character.** For `p ≡ 5 (mod 8)` and a quartic character `χ` of
`ZMod p` with `χ(2) = i`, the Jacobi sum `J(χ, χ)` is `a + bi` with `a² + b² = p`, it induces `χ`
(`χ(n) = (n/J)₄`), and `a ≡ 3 (mod 4)`, `b ≡ 6 (mod 8)`. -/
theorem jacobiSum_pinned' {p : ℕ} [hp : Fact p.Prime] (hp8 : p % 8 = 5) (χ : MulChar (ZMod p) ℂ)
    (hχ4 : χ ^ 4 = 1) (hχ2 : χ 2 = I) :
    ∃ a b : ℤ, a ^ 2 + b ^ 2 = p ∧ jacobiSum χ χ = ((⟨a, b⟩ : GaussianInt) : ℂ) ∧
      (∀ n : ℤ, χ n = qsym ⟨a, b⟩ n) ∧ a % 4 = 3 ∧ b % 8 = 6 := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨a₀, b₀, hab₀, hb₀, χ₁, hχ₁, rfl⟩ := exists_inducing hp8 χ hχ4 hχ2
  have h2 : χ₁ 2 = gi := by
    apply GaussianInt.toComplex_injective
    rw [toComplex_gi, ← hχ2]; rfl
  have hdvd := jacobiSum_sub_one_dvd hab₀ hp8 hχ₁ h2
  have hJ := Reciprocity.jacobiSum_eq hab₀ hp2 hχ₁ hb₀
  set J := jacobiSum χ₁ χ₁ with hJdef
  have hJmk : J = ⟨J.re, J.im⟩ := rfl
  set a := J.re
  set b := J.im
  have hab : a ^ 2 + b ^ 2 = p := by
    rcases hJ with h | h <;> simp only [a, b, h, Zsqrtd.re_neg, Zsqrtd.im_neg] <;> (rw [← hab₀]; try ring)
  have hind : ∀ n : ℤ, χ₁ n = qres ⟨a, b⟩ n := by
    intro n
    rw [hχ₁, ← hJmk]
    rcases hJ with h | h
    · rw [h]
    · rw [h, qres_neg_left]
  obtain ⟨⟨s, t⟩, hst⟩ := hdvd
  have hre : a - 1 = 2 * s - 2 * t := by
    have := congrArg Zsqrtd.re hst
    simp only [Zsqrtd.re_sub, Zsqrtd.re_one, Zsqrtd.re_mul] at this; linarith
  have him : b = 2 * s + 2 * t := by
    have := congrArg Zsqrtd.im hst
    simp only [Zsqrtd.im_sub, Zsqrtd.im_one, Zsqrtd.im_mul] at this; linarith
  have hb : 2 ∣ b := ⟨s + t, by omega⟩
  have hpa : (a + b) % 4 = 1 := by omega
  have h2q : qres ⟨a, b⟩ 2 = gi := by
    have := hind 2; push_cast at this; rw [← this, h2]
  rw [Reciprocity.qres_two' hp.out hab hp2 hb hpa] at h2q
  obtain ⟨ha3, hb6⟩ := pinned_arith hb hpa (ipow_eq_gi h2q)
  refine ⟨a, b, hab, ?_, fun n => ?_, ha3, hb6⟩
  · rw [jacobiSum_ringHomComp, ← hJmk]
  · rw [MulChar.ringHomComp_apply, hind, qsym_eq_qres]

/-- **Item 1.** The Jacobi sum `J(χ, χ) = a + bi` of the pinned quartic character is a prime of norm
`p` that induces `χ`: `a² + b² = p` and `χ(n) = (n/J)₄` for every integer `n`. -/
theorem jacobiSum_induces' {p : ℕ} [hp : Fact p.Prime] {a b : ℤ} (hp8 : p % 8 = 5) (χ : MulChar (ZMod p) ℂ) (hχ4 : χ ^ 4 = 1)
    (hχ2 : χ 2 = I) (hJ : jacobiSum χ χ = ((⟨a, b⟩ : GaussianInt) : ℂ)) :
    a ^ 2 + b ^ 2 = p ∧ ∀ n : ℤ, χ n = qsym ⟨a, b⟩ n := by
  obtain ⟨a', b', hab', hJ', hχ', ha3, hb6⟩ := jacobiSum_pinned' hp8 χ hχ4 hχ2
  have e : (⟨a, b⟩ : GaussianInt) = ⟨a', b'⟩ := GaussianInt.toComplex_injective (hJ.symm.trans hJ')
  obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := ⟨congrArg Zsqrtd.re e, congrArg Zsqrtd.im e⟩
  exact ⟨hab', hχ'⟩

/-- **Item 2.** `Re J(χ, χ) ≡ 3 (mod 4)`. -/
theorem jacobiSum_re_mod_four' {p : ℕ} [hp : Fact p.Prime] {a b : ℤ} (hp8 : p % 8 = 5) (χ : MulChar (ZMod p) ℂ) (hχ4 : χ ^ 4 = 1)
    (hχ2 : χ 2 = I) (hJ : jacobiSum χ χ = ((⟨a, b⟩ : GaussianInt) : ℂ)) :
    a % 4 = 3 := by
  obtain ⟨a', b', hab', hJ', hχ', ha3, hb6⟩ := jacobiSum_pinned' hp8 χ hχ4 hχ2
  have e : (⟨a, b⟩ : GaussianInt) = ⟨a', b'⟩ := GaussianInt.toComplex_injective (hJ.symm.trans hJ')
  obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := ⟨congrArg Zsqrtd.re e, congrArg Zsqrtd.im e⟩
  exact ha3

/-- **Item 3.** `Im J(χ, χ) ≡ 6 (mod 8)`. -/
theorem jacobiSum_im_mod_eight' {p : ℕ} [hp : Fact p.Prime] {a b : ℤ} (hp8 : p % 8 = 5) (χ : MulChar (ZMod p) ℂ) (hχ4 : χ ^ 4 = 1)
    (hχ2 : χ 2 = I) (hJ : jacobiSum χ χ = ((⟨a, b⟩ : GaussianInt) : ℂ)) :
    b % 8 = 6 := by
  obtain ⟨a', b', hab', hJ', hχ', ha3, hb6⟩ := jacobiSum_pinned' hp8 χ hχ4 hχ2
  have e : (⟨a, b⟩ : GaussianInt) = ⟨a', b'⟩ := GaussianInt.toComplex_injective (hJ.symm.trans hJ')
  obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := ⟨congrArg Zsqrtd.re e, congrArg Zsqrtd.im e⟩
  exact hb6

/-- **Theorem A, first identity, for the Jacobi sum.** For `p ≡ 5 (mod 8)`, `χ` quartic with
`χ(2) = i` and `J(χ, χ) = a + bi`: the first class-sum identity at `c = J`. -/
theorem class_sum_first_jacobi' {p : ℕ} [hp : Fact p.Prime] {a b : ℤ} (hp8 : p % 8 = 5) (χ : MulChar (ZMod p) ℂ) (hχ4 : χ ^ 4 = 1)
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
  obtain ⟨a', b', hab', hJ', hχ', ha3, hb6⟩ := jacobiSum_pinned' hp8 χ hχ4 hχ2
  have e : (⟨a, b⟩ : GaussianInt) = ⟨a', b'⟩ := GaussianInt.toComplex_injective (hJ.symm.trans hJ')
  obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := ⟨congrArg Zsqrtd.re e, congrArg Zsqrtd.im e⟩
  have hpin : qsym ⟨a, b⟩ 2 = I := by have := hχ' 2; push_cast at this; rw [← this, hχ2]
  have hb : 2 ∣ b := ⟨b / 2, by omega⟩
  exact class_sum_first_primary' hab' hp8 χ hχ' hpin hb ha3 hm n

/-- **Theorem A, second identity, for the Jacobi sum.** For `p ≡ 5 (mod 8)`, `χ` quartic with
`χ(2) = i` and `J(χ, χ) = a + bi`: the second class-sum identity at `c = J`. -/
theorem class_sum_second_jacobi' {p : ℕ} [hp : Fact p.Prime] {a b : ℤ} (hp8 : p % 8 = 5) (χ : MulChar (ZMod p) ℂ) (hχ4 : χ ^ 4 = 1)
    (hχ2 : χ 2 = I) (hJ : jacobiSum χ χ = ((⟨a, b⟩ : GaussianInt) : ℂ)) (n : ℤ) :
    (((-1) ^ ((p - 5) / 8) *
        (gaussSum χ ZMod.stdAddChar / (Real.sqrt p : ℂ) *
          ((((⟨a, b⟩ : GaussianInt)) : ℂ) / (Real.sqrt p : ℂ)) ^ n).re : ℝ) : ℂ) =
      1 / (2 * I) *
        (g4 ⟨a, b⟩ 1 / (Real.sqrt p : ℂ) * ((((⟨a, b⟩ : GaussianInt)) : ℂ) / (Real.sqrt p : ℂ)) ^ n +
          g4 ⟨a, -b⟩ 1 / (Real.sqrt p : ℂ) *
            ((((⟨a, -b⟩ : GaussianInt)) : ℂ) / (Real.sqrt p : ℂ)) ^ n) := by
  obtain ⟨a', b', hab', hJ', hχ', ha3, hb6⟩ := jacobiSum_pinned' hp8 χ hχ4 hχ2
  have e : (⟨a, b⟩ : GaussianInt) = ⟨a', b'⟩ := GaussianInt.toComplex_injective (hJ.symm.trans hJ')
  obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := ⟨congrArg Zsqrtd.re e, congrArg Zsqrtd.im e⟩
  have hpin : qsym ⟨a, b⟩ 2 = I := by have := hχ' 2; push_cast at this; rw [← this, hχ2]
  have hb : 2 ∣ b := ⟨b / 2, by omega⟩
  exact class_sum_second_primary' hab' hp8 χ hχ' hpin hb ha3 n

end QuarticGauss
