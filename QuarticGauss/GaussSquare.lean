module

public import QuarticGauss.JacobiPinned

@[expose] public section

/-!
# The square of the normalized Gauss sum at a primary prime of degree one

For `c = a + bi` primary (`b` even, `a + b ≡ 1 (mod 4)`) of prime norm `p`:
`g̃(c)² = -c/|c|`, `g̃(c) = g₄(1, c)/√p`. By the dictionary `g₄(1, c) = conj(χ(2a)) τ(χ)`; then
`τ(χ)² = J(χ, χ) τ(χ²)`, `χ²` is the Legendre symbol, `τ(χ²) = √p` by Gauss's theorem, `χ(a)² = 1`,
`χ(2)² = (2/p)`, and `J(χ, χ) = ∓c` by the congruence modulo `2 + 2i`.
-/

noncomputable section

open Complex ComplexConjugate Finset

namespace QuarticGauss

section Square

variable {p : ℕ} [hp : Fact p.Prime] {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2)
  {χ : MulChar (ZMod p) GaussianInt} (hχ : ∀ n : ℤ, χ n = Reciprocity.qres ⟨a, b⟩ n)
include hab hp2 hχ

omit hab hp2 hχ in
theorem pm_one_of_gi_pow_sq (k : ℕ) : (Reciprocity.gi ^ k) ^ 2 = 1 ∨ (Reciprocity.gi ^ k) ^ 2 = -1 :=
  gi_pow_sq_eq k

/-- `χ²` is the Legendre symbol. -/
theorem chi_sq_apply {t : ZMod p} (ht : t ≠ 0) : χ t ^ 2 = (quadraticChar (ZMod p) t : GaussianInt) := by
  obtain ⟨k, hk⟩ := Reciprocity.chi_eq_pow hab hp2 hχ ht
  have hr : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have heul : Reciprocity.phi p a b hab (χ t ^ 2) =
      Reciprocity.phi p a b hab (quadraticChar (ZMod p) t : GaussianInt) := by
    rw [map_pow, Reciprocity.phi_chi hab hp2 hχ, Reciprocity.phi_intCast,
      quadraticChar_eq_pow_of_char_ne_two' hr, ZMod.card, ← pow_mul]
    congr 1
    have := hp.out.eq_one_or_self_of_dvd 2; have := hp.out.two_le
    have h4 := Reciprocity.p_mod_four hab hp2
    omega
  have h2z := Reciprocity.two_ne_zero_zmod hp2
  rcases quadraticChar_dichotomy (F := ZMod p) ht with hq | hq <;> rw [hq] at heul ⊢ <;>
    rcases pm_one_of_gi_pow_sq k with h | h <;> rw [← hk] at h <;> rw [h] at heul ⊢ <;>
    first
    | rfl
    | (exfalso; push_cast at heul; simp at heul
       first
       | exact h2z (by linear_combination -heul)
       | exact h2z (by linear_combination heul))

end Square

theorem dvd_intCast_two_two {n : ℤ} (h : (⟨2, 2⟩ : GaussianInt) ∣ (n : GaussianInt)) : n % 4 = 0 := by
  obtain ⟨z, hz⟩ := h
  have h1 := congrArg Zsqrtd.re hz
  have h2 := congrArg Zsqrtd.im hz
  simp only [Zsqrtd.re_intCast, Zsqrtd.im_intCast, Zsqrtd.re_mul, Zsqrtd.im_mul] at h1 h2
  omega

/-- **The square of the normalized Gauss sum.** For `c = a + bi` primary (`b` even,
`a + b ≡ 1 (mod 4)`) of prime norm `p`: `(g₄(1, c)/√p)² = -c/√p`, that is `g̃(c)² = -c/|c|`. -/
theorem g4_sq' {p : ℕ} [hp : Fact p.Prime] {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hb : 2 ∣ b)
    (hpa : (a + b) % 4 = 1) :
    (g4 ⟨a, b⟩ 1 / (Real.sqrt p : ℂ)) ^ 2 = -((((⟨a, b⟩ : GaussianInt)) : ℂ) / (Real.sqrt p : ℂ)) := by
  have hao : a % 2 = 1 := by omega
  have hp2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨w, rfl⟩ := hb
    obtain ⟨u, rfl⟩ : ∃ u, a = 2 * u + 1 := ⟨a / 2, by omega⟩
    have : 4 * (u * u + u + w * w) + 1 = 2 := by push_cast at hab; linarith
    omega
  have hp4 := Reciprocity.p_mod_four hab hp2
  obtain ⟨χ₁, hχ₁⟩ := Reciprocity.exists_chi hab hp2
  set ψ := χ₁.ringHomComp GaussianInt.toComplex
  have hψ : ∀ n : ℤ, ψ n = qsym ⟨a, b⟩ n := fun n => by
    rw [MulChar.ringHomComp_apply, hχ₁, qsym_eq_qres]
  -- the dictionary
  have h1 : ¬ (⟨a, b⟩ : GaussianInt) ∣ 1 := by
    rw [dvd_iff_phi hab, map_one]; exact one_ne_zero
  have hg := g4_eq_gaussSum' hab hp2 ψ hψ h1
  have hq2a : qsym ⟨a, b⟩ (2 * a * 1) = GaussianInt.toComplex (χ₁ 2 * χ₁ a) := by
    rw [qsym_eq_qres, show (2 * (a : GaussianInt) * 1) = ((2 * a : ℤ) : GaussianInt) by push_cast; ring,
      ← hχ₁, ← map_mul]
    push_cast; rfl
  -- `χ(a)² = 1`
  obtain ⟨K, hK, hK1, hK3⟩ := Reciprocity.chi_a_ipow hab hp2 hχ₁ hb
  have hKe : K % 2 = 0 := by
    rcases (by omega : a % 4 = 1 ∨ a % 4 = 3) with h | h
    · rw [hK1 h]; omega
    · rw [hK3 h]; omega
  have ha2 : χ₁ a ^ 2 = 1 := by
    rw [hK, sq, ← Reciprocity.ipow_add, Reciprocity.ipow_congr (show (K + K) % 4 = (0 : ℤ) % 4 by omega),
      Reciprocity.ipow_zero]
  -- `χ(2)²`
  have h2q : χ₁ 2 = Reciprocity.ipow (a * b / 2) := by
    have := hχ₁ 2; push_cast at this; rw [this, Reciprocity.qres_two_chi hab hp2 hχ₁ hb hpa]
  set s := χ₁ 2 ^ 2 with hs
  have hsval : (b % 4 = 0 → s = 1) ∧ (b % 4 = 2 → s = -1) := by
    obtain ⟨w, rfl⟩ := hb
    have e : a * (2 * w) / 2 = a * w := by
      rw [show a * (2 * w) = 2 * (a * w) by ring, Int.mul_ediv_cancel_left _ two_ne_zero]
    rw [hs, h2q, e, sq, ← Reciprocity.ipow_add]
    have hm : (a * w) % 2 = w % 2 := by rw [Int.mul_emod, hao]; simp
    constructor
    · intro h; rw [Reciprocity.ipow_congr (show (a * w + a * w) % 4 = (0 : ℤ) % 4 by omega),
        Reciprocity.ipow_zero]
    · intro h; rw [Reciprocity.ipow_congr (show (a * w + a * w) % 4 = ((2 : ℕ) : ℤ) % 4 by omega),
        Reciprocity.ipow_natCast]; decide
  -- `J ≡ p - 3 + s (mod 2 + 2i)` and `J = ±c`
  have hcong := jacobiSum_congr hab hp2 hχ₁
  have hinv : χ₁ ((2 : ZMod p)⁻¹) ^ 2 = s := by
    have e : χ₁ ((2 : ZMod p)⁻¹) * χ₁ 2 = 1 := by
      rw [← map_mul, inv_mul_cancel₀ (Reciprocity.two_ne_zero_zmod hp2), map_one]
    have hs2 : s ^ 2 = 1 := by
      rcases hb with ⟨w, hw⟩
      rcases (by omega : b % 4 = 0 ∨ b % 4 = 2) with h | h
      · rw [hsval.1 h]; norm_num
      · rw [hsval.2 h]; norm_num
    calc χ₁ ((2 : ZMod p)⁻¹) ^ 2 = χ₁ ((2 : ZMod p)⁻¹) ^ 2 * s ^ 2 := by rw [hs2, mul_one]
      _ = (χ₁ ((2 : ZMod p)⁻¹) * χ₁ 2) ^ 2 * s := by rw [hs]; ring
      _ = s := by rw [e]; ring
  rw [hinv] at hcong
  have hc1 : (⟨2, 2⟩ : GaussianInt) ∣ ⟨a, b⟩ - 1 :=
    ⟨⟨(a - 1 + b) / 4, (b - a + 1) / 4⟩, by ext <;> simp <;> omega⟩
  have hJ := Reciprocity.jacobiSum_eq hab hp2 hχ₁ hb
  obtain ⟨u, hu⟩ : ∃ u, a = 2 * u + 1 := ⟨a / 2, by omega⟩
  have hsJ : s * jacobiSum χ₁ χ₁ = -⟨a, b⟩ := by
    obtain ⟨w, rfl⟩ := hb
    have hp' : (p : ℤ) = 4 * (u * u + u + w * w) + 1 := by rw [← hab, hu]; ring
    rcases (by omega : (2 * w) % 4 = 0 ∨ (2 * w) % 4 = 2) with h | h
    · rw [hsval.1 h, one_mul]
      rcases hJ with e | e
      · exfalso
        have hd : (⟨2, 2⟩ : GaussianInt) ∣ (((-(p - 3 : ℕ) : ℤ)) : GaussianInt) := by
          have := dvd_sub hcong hc1
          rw [e, hsval.1 h] at this
          convert this using 1; push_cast; ring
        have := dvd_intCast_two_two hd
        have hw2 : w % 2 = 0 := by omega
        obtain ⟨v, rfl⟩ : ∃ v, w = 2 * v := ⟨w / 2, by omega⟩
        have : (p : ℤ) = 4 * (u * u + u) + 16 * (v * v) + 1 := by rw [hp']; ring
        have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
        push_cast [Nat.cast_sub hp3] at *
        have : (u * u + u) % 2 = 0 := by
          have := Int.emod_two_eq_zero_or_one u
          rcases this with h' | h' <;> simp [Int.add_emod, Int.mul_emod, h']
        omega
      · exact e
    · rw [hsval.2 h]
      rcases hJ with e | e
      · rw [e]; ring
      · exfalso
        have hd : (⟨2, 2⟩ : GaussianInt) ∣ (((-(p - 3 : ℕ) : ℤ)) : GaussianInt) := by
          have := dvd_add hcong hc1
          rw [e, hsval.2 h] at this
          convert this using 1; push_cast; ring
        have := dvd_intCast_two_two hd
        have hw2 : w % 2 = 1 := by omega
        obtain ⟨v, rfl⟩ : ∃ v, w = 2 * v + 1 := ⟨w / 2, by omega⟩
        have : (p : ℤ) = 4 * (u * u + u) + 16 * (v * v + v) + 5 := by rw [hp']; ring
        have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
        push_cast [Nat.cast_sub hp3] at *
        have : (u * u + u) % 2 = 0 := by
          have := Int.emod_two_eq_zero_or_one u
          rcases this with h' | h' <;> simp [Int.add_emod, Int.mul_emod, h']
        omega
  -- `τ(χ)² = J(χ, χ) τ(χ²)` and `τ(χ²) = √p`
  have hr : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  set qc := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have hψψ : ψ * ψ = qc := by
    apply MulChar.ext
    intro t
    rw [MulChar.coeToFun_mul, Pi.mul_apply, ← sq]
    simp only [ψ, qc, MulChar.ringHomComp_apply]
    rw [← map_pow, chi_sq_apply hab hp2 hχ₁ t.ne_zero]
    simp
  have hqc : qc ≠ 1 := (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr (quadraticChar_ne_one hr)
  have hτ := jacobiSum_mul_nontrivial (by rw [hψψ]; exact hqc) (ZMod.stdAddChar (N := p))
  rw [hψψ, Reciprocity.gaussSum_quadraticChar' hp2, ite_eq_left_of_eq_true _ _ (eq_true hp4), jacobiSum_ringHomComp] at hτ
  -- assemble
  have hsqrt : ((Real.sqrt p : ℝ) : ℂ) ^ 2 = p := by
    rw [← ofReal_pow, Real.sq_sqrt (by positivity)]; simp
  have hsq0 : ((Real.sqrt p : ℝ) : ℂ) ≠ 0 := by
    rw [ofReal_ne_zero]; exact (Real.sqrt_pos.mpr (by exact_mod_cast hp.out.pos)).ne'
  have hconj : conj (GaussianInt.toComplex (χ₁ 2 * χ₁ a)) ^ 2 = GaussianInt.toComplex s := by
    rw [← map_pow, ← map_pow, mul_pow, ha2, mul_one]
    rcases hb with ⟨w, hw⟩
    rcases (by omega : b % 4 = 0 ∨ b % 4 = 2) with h | h
    · rw [← hs, hsval.1 h]; simp
    · rw [← hs, hsval.2 h]; simp
  rw [div_pow, hg, hq2a, mul_pow, hconj, sq (gaussSum ψ ZMod.stdAddChar), ← hτ, hsqrt]
  have e2 : GaussianInt.toComplex s * (((Real.sqrt p : ℝ) : ℂ) * GaussianInt.toComplex (jacobiSum χ₁ χ₁)) =
      ((Real.sqrt p : ℝ) : ℂ) * GaussianInt.toComplex (s * jacobiSum χ₁ χ₁) := by rw [map_mul]; ring
  rw [e2, hsJ, map_neg]
  have hp0 : (p : ℂ) = ((Real.sqrt p : ℝ) : ℂ) ^ 2 := hsqrt.symm
  rw [hp0]
  field_simp

end QuarticGauss
