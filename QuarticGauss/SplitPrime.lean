module

public import Mathlib
public import QuarticGauss.Dictionary
public import QuarticGauss.Reduce

@[expose] public section

/-!
# Quartic Gauss sums at split primes of `ℤ[i]`, for the actual objects

For `c = a + bi` with `a² + b² = p` prime, `p ≠ 2`:

* `etilde z = exp(2πi (z + conj z))`;
* `qsym c d`, the quartic residue symbol `(d/c)₄`: the power of `i` congruent to
  `d^((N(c) - 1)/4)` modulo `c`, and `0` if `c ∣ d`;
* `g4 c ν = ∑_{d mod c} (d/c)₄ ẽ(νd/c)`, a sum over the residue ring `ℤ[i]/(c)`.

The residue map `φ : ℤ[i] → ZMod p`, `x + yi ↦ x + yι` with `ι = -a/b`, has kernel `(c)`.
-/

open Complex ComplexConjugate Real

noncomputable section

namespace QuarticGauss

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


/-! ## The residue map -/

section Residue

variable {p : ℕ} [hp : Fact p.Prime] {a b : ℤ}

theorem b_ne_zero (hab : a ^ 2 + b ^ 2 = p) : (b : ZMod p) ≠ 0 := by
  intro hb
  have hb' : (p : ℤ) ∣ b := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb
  have ha2 : ((a : ZMod p)) ^ 2 = 0 := by
    have := congrArg (fun x : ℤ => (x : ZMod p)) hab
    simp only [Int.cast_add, Int.cast_pow, Int.cast_natCast, ZMod.natCast_self, hb] at this
    simpa using this
  have ha' : (p : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp (pow_eq_zero_iff two_ne_zero |>.mp ha2)
  obtain ⟨a', rfl⟩ := ha'
  obtain ⟨b', rfl⟩ := hb'
  have h1 : (p : ℤ) * (p * (a' ^ 2 + b' ^ 2)) = p * 1 := by linear_combination hab
  have h2 : (p : ℤ) * (a' ^ 2 + b' ^ 2) = 1 := mul_left_cancel₀ (by exact_mod_cast hp.out.ne_zero) h1
  have h3 : (p : ℤ) ∣ 1 := ⟨_, h2.symm⟩
  have : (p : ℤ) ≤ 1 := Int.le_of_dvd one_pos h3
  have := hp.out.two_le
  omega

theorem a_ne_zero (hab : a ^ 2 + b ^ 2 = p) : (a : ZMod p) ≠ 0 :=
  b_ne_zero (a := b) (b := a) (by linear_combination hab)

/-- `ι = -a/b`, the image of `i` modulo `c = a + bi`. -/
def iota (p : ℕ) (a b : ℤ) : ZMod p := -(a : ZMod p) * (b : ZMod p)⁻¹

theorem iota_sq (hab : a ^ 2 + b ^ 2 = p) : iota p a b * iota p a b = -1 := by
  have hb := b_ne_zero hab
  have h : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 = 0 := by
    have := congrArg (fun x : ℤ => (x : ZMod p)) hab
    simpa using this
  unfold iota
  field_simp
  linear_combination h

theorem a_add_b_iota (hab : a ^ 2 + b ^ 2 = p) : (a : ZMod p) + b * iota p a b = 0 := by
  have hb := b_ne_zero hab
  unfold iota
  field_simp
  ring

/-- The residue map `ℤ[i] → ZMod p`, `x + yi ↦ x + yι`. -/
def phi (p : ℕ) [Fact p.Prime] (a b : ℤ) (hab : a ^ 2 + b ^ 2 = p) : GaussianInt →+* ZMod p :=
  Zsqrtd.lift ⟨iota p a b, by rw [iota_sq hab]; simp⟩

theorem phi_apply (hab : a ^ 2 + b ^ 2 = p) (d : GaussianInt) :
    phi p a b hab d = (d.re : ZMod p) + d.im * iota p a b := by
  simp [phi]

theorem phi_I (hab : a ^ 2 + b ^ 2 = p) : phi p a b hab ⟨0, 1⟩ = iota p a b := by
  simp [phi_apply]

theorem phi_intCast (hab : a ^ 2 + b ^ 2 = p) (n : ℤ) : phi p a b hab n = n := map_intCast _ n

theorem phi_surjective (hab : a ^ 2 + b ^ 2 = p) : Function.Surjective (phi p a b hab) := by
  intro t
  refine ⟨((t.val : ℤ) : GaussianInt), ?_⟩
  rw [phi_intCast]
  simp

/-- **The kernel of the residue map is `(c)`.** -/
theorem dvd_iff_phi (hab : a ^ 2 + b ^ 2 = p) (d : GaussianInt) :
    (⟨a, b⟩ : GaussianInt) ∣ d ↔ phi p a b hab d = 0 := by
  constructor
  · rintro ⟨e, rfl⟩
    rw [map_mul, phi_apply]
    simp [a_add_b_iota hab]
  · intro h
    rw [phi_apply] at h
    have hx : (d.re : ZMod p) = -(d.im : ZMod p) * iota p a b := by linear_combination h
    have ha : (a : ZMod p) = -(b : ZMod p) * iota p a b := by linear_combination a_add_b_iota hab
    have hi := iota_sq hab
    have h1 : (p : ℤ) ∣ d.re * a + d.im * b := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hx, ha]
      linear_combination (d.im : ZMod p) * (b : ZMod p) * hi
    have h2 : (p : ℤ) ∣ d.im * a - d.re * b := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hx, ha]
      ring
    have hc : (⟨a, b⟩ : GaussianInt) * star ⟨a, b⟩ = (p : GaussianInt) := by
      rw [← Zsqrtd.norm_eq_mul_conj]
      simp only [Zsqrtd.norm_def]
      exact_mod_cast (show (a * a - -1 * b * b : ℤ) = p by linear_combination hab)
    have hdc : (p : GaussianInt) ∣ d * star ⟨a, b⟩ := by
      have : ((p : ℤ) : GaussianInt) ∣ d * star ⟨a, b⟩ := by
        rw [Zsqrtd.intCast_dvd]
        simp only [Zsqrtd.star_mk, Zsqrtd.re_mul, Zsqrtd.im_mul]
        constructor
        · convert h1 using 1; ring
        · convert h2 using 1; ring
      simpa using this
    rw [← hc] at hdc
    have hne : star (⟨a, b⟩ : GaussianInt) ≠ 0 := by
      intro h0
      have h3 := congrArg Zsqrtd.re h0
      have h4 := congrArg Zsqrtd.im h0
      simp only [Zsqrtd.star_mk] at h3 h4
      have h3' : a = 0 := h3
      have h4' : b = 0 := by have : -b = 0 := h4; omega
      have : (p : ℤ) = 0 := by rw [← hab, h3', h4']; ring
      exact hp.out.ne_zero (by exact_mod_cast this)
    exact (mul_dvd_mul_iff_right hne).mp hdc

theorem two_ne_zero_zmod (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
  rcases (Nat.dvd_prime Nat.prime_two).mp this with h1 | h1
  · exact hp.out.one_lt.ne' h1
  · exact hp2 h1

theorem p_mod_four (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2) : p % 4 = 1 := by
  have hodd : p % 2 = 1 := (Nat.Prime.eq_one_or_self_of_dvd hp.out 2 |>.mt (by omega) |> fun h => by
    rcases Nat.even_or_odd p with ⟨k, hk⟩ | ⟨k, hk⟩
    · exfalso; apply h; exact ⟨k, by omega⟩
    · omega)
  have h4 : ((a : ZMod 4)) ^ 2 + (b : ZMod 4) ^ 2 = ((p : ℤ) : ZMod 4) := by
    have := congrArg (fun x : ℤ => (x : ZMod 4)) hab
    simpa using this
  have key : ∀ x y : ZMod 4, x ^ 2 + y ^ 2 ≠ 3 := by decide
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hp4 with h | h
  · exact h
  · exfalso
    apply key (a : ZMod 4) (b : ZMod 4)
    rw [h4]
    have : ((p : ℤ) : ZMod 4) = ((p % 4 : ℕ) : ZMod 4) := by
      push_cast
      rw [ZMod.natCast_mod]
    rw [this, h]
    rfl

omit hp in
theorem qexp_eq (hab : a ^ 2 + b ^ 2 = p) : qexp ⟨a, b⟩ = (p - 1) / 4 := by
  have : (⟨a, b⟩ : GaussianInt).norm = p := by
    simp only [Zsqrtd.norm_def]
    linear_combination hab
  simp [qexp, this]

theorem one_ne_neg_one_zmod (hp2 : p ≠ 2) : (1 : ZMod p) ≠ -1 := by
  intro h
  apply two_ne_zero_zmod hp2
  linear_combination h

/-- The symbol depends only on the residue. -/
theorem qsym_congr (hab : a ^ 2 + b ^ 2 = p) {d d' : GaussianInt}
    (h : phi p a b hab d = phi p a b hab d') : qsym ⟨a, b⟩ d = qsym ⟨a, b⟩ d' := by
  simp only [qsym, dvd_iff_phi hab, map_sub, map_add, map_pow, h]

/-- The symbol at a residue whose `Q`-th power is `ι^k`. -/
theorem qsym_eq_I_pow (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2) {d : GaussianInt}
    (hd : phi p a b hab d ≠ 0) {k : ℕ} (hk : phi p a b hab d ^ ((p - 1) / 4) = iota p a b ^ k) :
    qsym ⟨a, b⟩ d = I ^ k := by
  have hi := iota_sq hab
  have h1 := one_ne_neg_one_zmod hp2
  have h2 := two_ne_zero_zmod hp2
  set ι := iota p a b
  have hi4 : ι ^ 4 = 1 := by linear_combination (ι * ι - 1) * hi
  have hk' : ι ^ k = ι ^ (k % 4) := by
    conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul, hi4, one_pow, one_mul]
  have hI : I ^ k = I ^ (k % 4) := by
    conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
  have hι1 : ι ≠ 1 := fun h => h1 (by rw [← hi, h]; ring)
  have hιm1 : ι ≠ -1 := fun h => h1 (by rw [← hi, h]; ring)
  have hιι : -ι ≠ ι := fun h => by
    have : (2 : ZMod p) * ι = 0 := by linear_combination -h
    rcases mul_eq_zero.mp this with h' | h'
    · exact h2 h'
    · have : (-1 : ZMod p) = 0 := by rw [← hi, h', mul_zero]
      exact one_ne_zero (neg_eq_zero.mp this)
  have hφi : phi p a b hab ⟨0, 1⟩ = ι := phi_I hab
  have hB : (-1 : ZMod p) ≠ 1 := fun h => h1 h.symm
  have hC : (-1 : ZMod p) ≠ ι := fun h => hιm1 h.symm
  have hD : -ι ≠ 1 := fun h => hιm1 (by linear_combination -h)
  have hF : -ι + 1 ≠ 0 := fun h => hι1 (by linear_combination -h)
  have e2 : ι ^ 2 = -1 := by rw [pow_two, hi]
  have e3 : ι ^ 3 = -ι := by linear_combination ι * hi
  have I3 : I ^ 3 = -I := by rw [pow_succ, Complex.I_sq]; ring
  simp only [qsym, dvd_iff_phi hab, map_sub, map_add, map_pow, map_one, hφi, qexp_eq hab, hk, hd,
    sub_eq_zero, hI, hk']
  have hlt : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases (k % 4)
  · simp
  · simp [hι1]
  · simp [e2, hB, hC]
  · simp [e3, I3, hD, hιι, hF]

/-- Every nonzero residue has `Q`-th power a power of `ι`. -/
theorem exists_pow_iota (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2) {t : ZMod p} (ht : t ≠ 0) :
    ∃ k : ℕ, t ^ ((p - 1) / 4) = iota p a b ^ k := by
  have hi := iota_sq hab
  set ι := iota p a b
  set y := t ^ ((p - 1) / 4)
  have h4 : 4 * ((p - 1) / 4) = p - 1 := by have := p_mod_four hab hp2; omega
  have hy : y ^ 4 = 1 := by
    rw [← pow_mul, mul_comm, h4]
    exact ZMod.pow_card_sub_one_eq_one ht
  have hprod : (y - 1) * (y + 1) * (y - ι) * (y + ι) = 0 := by
    linear_combination hy - (y ^ 2 - 1) * hi
  rcases mul_eq_zero.mp hprod with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact ⟨0, by simpa [sub_eq_zero] using h⟩
      · exact ⟨2, by rw [pow_two, hi]; linear_combination h⟩
    · exact ⟨1, by rw [pow_one]; linear_combination h⟩
  · exact ⟨3, by linear_combination h - ι * hi⟩

theorem qsym_eq_zero (hab : a ^ 2 + b ^ 2 = p) {d : GaussianInt} (hd : phi p a b hab d = 0) :
    qsym ⟨a, b⟩ d = 0 := by
  simp [qsym, (dvd_iff_phi hab d).mpr hd]

/-- **Multiplicativity of the symbol.** -/
theorem qsym_mul' (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2) (d d' : GaussianInt) :
    qsym ⟨a, b⟩ (d * d') = qsym ⟨a, b⟩ d * qsym ⟨a, b⟩ d' := by
  by_cases hd : phi p a b hab d = 0
  · rw [qsym_eq_zero hab hd, qsym_eq_zero hab (by rw [map_mul, hd, zero_mul]), zero_mul]
  by_cases hd' : phi p a b hab d' = 0
  · rw [qsym_eq_zero hab hd', qsym_eq_zero hab (by rw [map_mul, hd', mul_zero]), mul_zero]
  obtain ⟨k, hk⟩ := exists_pow_iota hab hp2 hd
  obtain ⟨j, hj⟩ := exists_pow_iota hab hp2 hd'
  rw [qsym_eq_I_pow hab hp2 hd hk, qsym_eq_I_pow hab hp2 hd' hj,
    qsym_eq_I_pow hab hp2 (k := k + j) (by rw [map_mul]; exact mul_ne_zero hd hd')
      (by rw [map_mul, mul_pow, hk, hj, pow_add]), pow_add]

/-- `ẽ` is periodic modulo `ℤ[i]`. -/
theorem etilde_add_gauss (z : ℂ) (w : GaussianInt) : etilde (z + w) = etilde z := by
  have hw : (w : ℂ) + conj (w : ℂ) = ((2 * w.re : ℤ) : ℂ) := by
    rw [GaussianInt.toComplex_def]
    apply Complex.ext
    · simp; ring
    · simp
  unfold etilde
  rw [map_add, show z + w + (conj z + conj (w : ℂ)) = (z + conj z) + ((w : ℂ) + conj (w : ℂ)) by ring,
    hw, mul_add, Complex.exp_add,
    show 2 * π * I * (((2 * w.re : ℤ) : ℂ)) = ((2 * w.re : ℤ) : ℂ) * (2 * π * I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem c_ne_zero (hab : a ^ 2 + b ^ 2 = p) : ((⟨a, b⟩ : GaussianInt) : ℂ) ≠ 0 := by
  rw [Ne, GaussianInt.toComplex_eq_zero]
  intro h
  have h3 : a = 0 := congrArg Zsqrtd.re h
  have h4 : b = 0 := congrArg Zsqrtd.im h
  have : (p : ℤ) = 0 := by rw [← hab, h3, h4]; ring
  exact hp.out.ne_zero (by exact_mod_cast this)

/-- The summand of `g₄` depends only on the residue. -/
theorem summand_congr (hab : a ^ 2 + b ^ 2 = p) (ν : GaussianInt) {d d' : GaussianInt}
    (h : phi p a b hab d = phi p a b hab d') :
    qsym ⟨a, b⟩ d * etilde ((ν : ℂ) * (d : ℂ) / ((⟨a, b⟩ : GaussianInt) : ℂ)) =
      qsym ⟨a, b⟩ d' * etilde ((ν : ℂ) * (d' : ℂ) / ((⟨a, b⟩ : GaussianInt) : ℂ)) := by
  rw [qsym_congr hab h]
  congr 1
  obtain ⟨k, hk⟩ := (dvd_iff_phi hab (d' - d)).mpr (by rw [map_sub, h, sub_self])
  have hd' : d' = d + ⟨a, b⟩ * k := by rw [← hk]; ring
  rw [hd', show ((ν : ℂ) * (((d + ⟨a, b⟩ * k : GaussianInt)) : ℂ) / ((⟨a, b⟩ : GaussianInt) : ℂ)) =
      (ν : ℂ) * (d : ℂ) / ((⟨a, b⟩ : GaussianInt) : ℂ) + ((ν * k : GaussianInt) : ℂ) by
    rw [GaussianInt.toComplex_add, GaussianInt.toComplex_mul, GaussianInt.toComplex_mul]
    field_simp [c_ne_zero hab], etilde_add_gauss]

/-- The residue ring `ℤ[i]/(c)` is `ZMod p`, by the residue map. -/
def resEquiv (hab : a ^ 2 + b ^ 2 = p) : (GaussianInt ⧸ Ideal.span {(⟨a, b⟩ : GaussianInt)}) ≃+* ZMod p :=
  (Ideal.quotEquivOfEq (by
    ext x
    rw [Ideal.mem_span_singleton, RingHom.mem_ker, dvd_iff_phi hab])).trans
    (RingHom.quotientKerEquivOfSurjective (phi_surjective hab))

theorem resEquiv_mk (hab : a ^ 2 + b ^ 2 = p) (d : GaussianInt) :
    resEquiv hab (Ideal.Quotient.mk _ d) = phi p a b hab d := by
  simp [resEquiv, RingHom.quotientKerEquivOfSurjective_apply_mk]

theorem resEquiv_out (hab : a ^ 2 + b ^ 2 = p) (r : GaussianInt ⧸ Ideal.span {(⟨a, b⟩ : GaussianInt)}) :
    phi p a b hab (@Quotient.out _ (Submodule.quotientRel _) r) = resEquiv hab r := by
  rw [← resEquiv_mk hab]
  congr 1
  exact Quotient.out_eq r

/-- **The integers `0, …, p - 1` represent the residues modulo `c`.** -/
theorem residue_bijective' (hab : a ^ 2 + b ^ 2 = p) :
    Function.Bijective (fun n : Fin p =>
      (Ideal.Quotient.mk (Ideal.span {(⟨a, b⟩ : GaussianInt)}) ((n : ℕ) : GaussianInt))) := by
  have hNZ : NeZero p := ⟨hp.out.ne_zero⟩
  have h : (fun n : Fin p => (Ideal.Quotient.mk (Ideal.span {(⟨a, b⟩ : GaussianInt)}) ((n : ℕ) : GaussianInt))) =
      (resEquiv hab).symm ∘ (fun n : Fin p => ((n : ℕ) : ZMod p)) := by
    funext n
    simp only [Function.comp_apply]
    rw [RingEquiv.eq_symm_apply, resEquiv_mk, map_natCast]
  rw [h]
  refine (resEquiv hab).symm.bijective.comp ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y hxy => Fin.ext ?_, by simp⟩
  have := congrArg ZMod.val hxy
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] using this

/-- **`g₄` as a sum over `ZMod p`.** -/
theorem g4_eq_sum' (hab : a ^ 2 + b ^ 2 = p) (ν : GaussianInt) :
    g4 ⟨a, b⟩ ν = ∑ t : ZMod p, qsym ⟨a, b⟩ ((t.val : ℤ) : GaussianInt) *
      etilde ((ν : ℂ) * ((((t.val : ℤ) : GaussianInt)) : ℂ) / ((⟨a, b⟩ : GaussianInt) : ℂ)) := by
  set H : ZMod p → ℂ := fun t => qsym ⟨a, b⟩ ((t.val : ℤ) : GaussianInt) *
      etilde ((ν : ℂ) * ((((t.val : ℤ) : GaussianInt)) : ℂ) / ((⟨a, b⟩ : GaussianInt) : ℂ))
  have hG : ∀ r, qsym ⟨a, b⟩ (@Quotient.out _ (Submodule.quotientRel _) r) *
      etilde ((ν : ℂ) * ((@Quotient.out _ (Submodule.quotientRel (Ideal.span {(⟨a, b⟩ : GaussianInt)})) r :
        GaussianInt) : ℂ) / ((⟨a, b⟩ : GaussianInt) : ℂ)) = H (resEquiv hab r) := by
    intro r
    apply summand_congr hab
    rw [resEquiv_out, phi_intCast]
    simp
  unfold g4
  simp only [hG]
  rw [show (fun r => H (resEquiv hab r)) = (fun r => H ((resEquiv hab).toEquiv r)) from rfl,
    finsum_comp_equiv (resEquiv hab).toEquiv (f := H), finsum_eq_sum_of_fintype]

theorem etilde_shift (hab : a ^ 2 + b ^ 2 = p) {x y : GaussianInt} (d : GaussianInt)
    (h : phi p a b hab x = phi p a b hab y) :
    etilde ((x : ℂ) * (d : ℂ) / ((⟨a, b⟩ : GaussianInt) : ℂ)) =
      etilde ((y : ℂ) * (d : ℂ) / ((⟨a, b⟩ : GaussianInt) : ℂ)) := by
  obtain ⟨k, hk⟩ := (dvd_iff_phi hab (x - y)).mpr (by rw [map_sub, h, sub_self])
  have hx : x = y + ⟨a, b⟩ * k := by rw [← hk]; ring
  rw [hx, show ((((y + ⟨a, b⟩ * k : GaussianInt)) : ℂ) * (d : ℂ) / ((⟨a, b⟩ : GaussianInt) : ℂ)) =
      (y : ℂ) * (d : ℂ) / ((⟨a, b⟩ : GaussianInt) : ℂ) + ((k * d : GaussianInt) : ℂ) by
    rw [GaussianInt.toComplex_add, GaussianInt.toComplex_mul, GaussianInt.toComplex_mul]
    field_simp [c_ne_zero hab], etilde_add_gauss]

/-- A character of `ZMod p` that agrees with the symbol on the integers agrees with it everywhere,
through the residue map. -/
theorem chi_phi (hab : a ^ 2 + b ^ 2 = p) (χ : MulChar (ZMod p) ℂ)
    (hχ : ∀ n : ℤ, χ n = qsym ⟨a, b⟩ n) (x : GaussianInt) : χ (phi p a b hab x) = qsym ⟨a, b⟩ x := by
  have h := hχ ((phi p a b hab x).val : ℤ)
  rw [show (((phi p a b hab x).val : ℤ) : ZMod p) = phi p a b hab x by simp] at h
  rw [h]
  apply qsym_congr hab
  rw [phi_intCast]
  simp

/-- **The quartic Gauss sum at a split prime, for every numerator prime to it.** For `c = a + bi` of
prime norm `p ≠ 2`, a character `χ` of `ZMod p` that agrees with `(·/c)₄` on the integers, and `ν`
prime to `c`: `g₄(ν, c) = conj((2aν/c)₄) τ(χ)`, with `τ(χ)` the Gauss sum for the standard additive
character of `ZMod p`. -/
theorem g4_eq_gaussSum' (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2) (χ : MulChar (ZMod p) ℂ)
    (hχ : ∀ n : ℤ, χ n = qsym ⟨a, b⟩ n) {ν : GaussianInt} (hν : ¬ (⟨a, b⟩ : GaussianInt) ∣ ν) :
    g4 ⟨a, b⟩ ν = conj (qsym ⟨a, b⟩ (2 * a * ν)) * gaussSum χ ZMod.stdAddChar := by
  have hφν : phi p a b hab ν ≠ 0 := fun h => hν ((dvd_iff_phi hab ν).mpr h)
  set A : ZMod p := (a : ZMod p) * phi p a b hab ν
  have hA : 2 * A ≠ 0 := mul_ne_zero (two_ne_zero_zmod hp2) (mul_ne_zero (a_ne_zero hab) hφν)
  have hχA : χ (2 * A) = qsym ⟨a, b⟩ (2 * a * ν) := by
    rw [← chi_phi hab χ hχ]
    congr 1
    rw [map_mul, map_mul, map_ofNat, phi_intCast]
    simp only [A]
    ring
  rw [g4_eq_sum' hab, ← hχA, ← dictionary' χ ZMod.stdAddChar A hA]
  refine Finset.sum_congr rfl fun t _ => ?_
  set ν0 : ℤ := ((phi p a b hab ν).val : ℤ)
  have hν0 : phi p a b hab ν = phi p a b hab (ν0 : GaussianInt) := by
    rw [phi_intCast]; simp [ν0]
  rw [etilde_shift hab _ hν0]
  have h1 := hχ (t.val : ℤ)
  rw [show ((t.val : ℤ) : ZMod p) = t by simp] at h1
  rw [← h1]
  congr 1
  have h2 := etilde_eq' p a b (ν0 * t.val) hab
  have hc : ((⟨a, b⟩ : GaussianInt) : ℂ) = (a : ℂ) + (b : ℂ) * I := GaussianInt.toComplex_def' a b
  unfold etilde
  rw [hc, show (((ν0 : GaussianInt)) : ℂ) * (((t.val : ℤ) : GaussianInt) : ℂ) = (((ν0 * t.val : ℤ)) : ℂ) by
    rw [← GaussianInt.toComplex_mul, ← Int.cast_mul, map_intCast], ← h2]
  congr 1
  simp [A, ν0, mul_assoc, mul_left_comm]

/-- **The symbol restricts to a character of `ZMod p`.** -/
theorem exists_mulChar' (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2) :
    ∃ χ : MulChar (ZMod p) ℂ, ∀ n : ℤ, χ n = qsym ⟨a, b⟩ n := by
  have hcg : ∀ t : ZMod p, phi p a b hab (((t.val : ℤ)) : GaussianInt) = t := by
    intro t; rw [phi_intCast]; simp
  set f : ZMod p → ℂ := fun t => qsym ⟨a, b⟩ ((t.val : ℤ) : GaussianInt)
  have f1 : f 1 = 1 := by
    show qsym ⟨a, b⟩ (((1 : ZMod p).val : ℤ) : GaussianInt) = 1
    rw [qsym_congr hab (d' := 1) (by rw [hcg, map_one])]
    have := qsym_eq_I_pow hab hp2 (d := 1) (k := 0) (by rw [map_one]; exact one_ne_zero) (by simp)
    simpa using this
  have fmul : ∀ s t, f (s * t) = f s * f t := by
    intro s t
    show qsym ⟨a, b⟩ (((s * t).val : ℤ) : GaussianInt) =
      qsym ⟨a, b⟩ ((s.val : ℤ) : GaussianInt) * qsym ⟨a, b⟩ ((t.val : ℤ) : GaussianInt)
    rw [← qsym_mul' hab hp2]
    apply qsym_congr hab
    rw [map_mul, hcg, hcg, hcg]
  have fnu : ∀ t : ZMod p, ¬ IsUnit t → f t = 0 := by
    intro t ht
    have h0 : t = 0 := by
      by_contra h
      exact ht (Ne.isUnit h)
    show qsym ⟨a, b⟩ ((t.val : ℤ) : GaussianInt) = 0
    exact qsym_eq_zero hab (by rw [hcg, h0])
  let χ : MulChar (ZMod p) ℂ :=
    { toFun := f, map_one' := f1, map_mul' := fmul, map_nonunit' := fnu }
  refine ⟨χ, fun n => ?_⟩
  show qsym ⟨a, b⟩ ((((n : ZMod p)).val : ℤ) : GaussianInt) = qsym ⟨a, b⟩ n
  apply qsym_congr hab
  rw [hcg, phi_intCast]

theorem iota_ne_zero (hab : a ^ 2 + b ^ 2 = p) : iota p a b ≠ 0 := by
  intro h
  have := iota_sq hab
  rw [h, mul_zero] at this
  exact one_ne_zero (neg_eq_zero.mp this.symm)

/-- `(i/c)₄ = i^Q`. -/
theorem qsym_I' (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2) :
    qsym ⟨a, b⟩ ⟨0, 1⟩ = I ^ ((p - 1) / 4) := by
  exact qsym_eq_I_pow hab hp2 (by rw [phi_I]; exact iota_ne_zero hab) (by rw [phi_I])

/-- `(-1/c)₄ = (-1)^Q`. -/
theorem qsym_neg_one' (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2) :
    qsym ⟨a, b⟩ (-1) = (-1) ^ ((p - 1) / 4) := by
  have h := qsym_eq_I_pow hab hp2 (d := -1) (k := 2 * ((p - 1) / 4))
    (by rw [map_neg, map_one]; exact neg_ne_zero.mpr one_ne_zero)
    (by rw [map_neg, map_one, pow_mul, pow_two, iota_sq hab])
  rw [h, pow_mul, Complex.I_sq]

/-- The symbol takes values of modulus one off `(c)`. -/
theorem qsym_mul_conj (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2) {d : GaussianInt}
    (hd : phi p a b hab d ≠ 0) : qsym ⟨a, b⟩ d * conj (qsym ⟨a, b⟩ d) = 1 := by
  obtain ⟨k, hk⟩ := exists_pow_iota hab hp2 hd
  rw [qsym_eq_I_pow hab hp2 hd hk, map_pow, Complex.conj_I, ← mul_pow]
  simp

theorem qsym_pow_four (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2) {d : GaussianInt}
    (hd : phi p a b hab d ≠ 0) : qsym ⟨a, b⟩ d ^ 4 = 1 := by
  obtain ⟨k, hk⟩ := exists_pow_iota hab hp2 hd
  rw [qsym_eq_I_pow hab hp2 hd hk, ← pow_mul, mul_comm, pow_mul, Complex.I_pow_four, one_pow]

omit hp in
theorem hab_star (hab : a ^ 2 + b ^ 2 = p) : a ^ 2 + (-b) ^ 2 = p := by linear_combination hab

theorem iota_star : iota p a (-b) = -iota p a b := by
  unfold iota
  push_cast
  rw [inv_neg]
  ring

theorem phi_star (hab : a ^ 2 + b ^ 2 = p) (d : GaussianInt) :
    phi p a (-b) (hab_star hab) (star d) = phi p a b hab d := by
  rw [phi_apply, phi_apply, iota_star]
  simp only [Zsqrtd.re_star, Zsqrtd.im_star]
  push_cast
  ring

/-- **The symbol at the conjugate prime.** `(d̄/c̄)₄ = conj((d/c)₄)`. -/
theorem qsym_star' (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2) (d : GaussianInt) :
    qsym ⟨a, -b⟩ (star d) = conj (qsym ⟨a, b⟩ d) := by
  by_cases hd : phi p a b hab d = 0
  · rw [qsym_eq_zero hab hd, qsym_eq_zero (hab_star hab) (by rw [phi_star hab, hd]), map_zero]
  obtain ⟨k, hk⟩ := exists_pow_iota hab hp2 hd
  have hd' : phi p a (-b) (hab_star hab) (star d) ≠ 0 := by rwa [phi_star hab]
  have hi := iota_sq hab
  rw [qsym_eq_I_pow hab hp2 hd hk,
    qsym_eq_I_pow (hab_star hab) hp2 hd' (k := 3 * k) (by
      rw [phi_star hab, hk, iota_star, pow_mul]
      congr 1
      linear_combination (iota p a b) * hi),
    map_pow, Complex.conj_I, pow_mul, show I ^ 3 = -I by rw [pow_succ, Complex.I_sq]; ring]

/-- The Gauss sum of the conjugate character. -/
theorem gaussSum_conj_char (χ χ' : MulChar (ZMod p) ℂ) (h : ∀ t, χ' t = conj (χ t)) :
    gaussSum χ' ZMod.stdAddChar = conj (χ (-1)) * conj (gaussSum χ ZMod.stdAddChar) := by
  unfold gaussSum
  rw [map_sum, Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.neg (ZMod p))]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Equiv.neg_apply, map_mul, h]
  rw [← AddChar.map_neg_eq_conj, show (-t : ZMod p) = -1 * t by ring, map_mul, map_mul]
  ring

/-- **The conjugation rule.** For `ν` with `c ∤ ν̄`: `g₄(ν, c̄) = conj(g₄(-ν̄, c))`. -/
theorem g4_star' (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2) {ν : GaussianInt}
    (hν : ¬ (⟨a, b⟩ : GaussianInt) ∣ star ν) :
    g4 ⟨a, -b⟩ ν = conj (g4 ⟨a, b⟩ (-star ν)) := by
  obtain ⟨χ, hχ⟩ := exists_mulChar' hab hp2
  obtain ⟨χ', hχ'⟩ := exists_mulChar' (hab_star hab) hp2
  have hval : ∀ t : ZMod p, χ' t = conj (χ t) := by
    intro t
    have h1 := hχ' (t.val : ℤ)
    have h2 := hχ (t.val : ℤ)
    rw [show ((t.val : ℤ) : ZMod p) = t by simp] at h1 h2
    rw [h1, h2, ← qsym_star' hab hp2]
    congr 1
  have hc1 : χ (-1) = (-1) ^ ((p - 1) / 4) := by
    rw [← qsym_neg_one' hab hp2, ← chi_phi hab χ hχ, map_neg (phi p a b hab), map_one]
  have hν' : ¬ (⟨a, -b⟩ : GaussianInt) ∣ ν := by
    rintro ⟨e, he⟩
    exact hν ⟨star e, by rw [he, star_mul', Zsqrtd.star_mk, neg_neg]⟩
  have hν'' : ¬ (⟨a, b⟩ : GaussianInt) ∣ -star ν := fun h => hν (dvd_neg.mp h)
  rw [g4_eq_gaussSum' (hab_star hab) hp2 χ' hχ' hν', g4_eq_gaussSum' hab hp2 χ hχ hν'',
    gaussSum_conj_char χ χ' hval, map_mul, Complex.conj_conj,
    show (2 * (a : GaussianInt) * ν) = star (2 * a * star ν) by simp [star_mul'], qsym_star' hab hp2,
    Complex.conj_conj, show (2 * (a : GaussianInt) * -star ν) = -1 * (2 * a * star ν) by ring,
    qsym_mul' hab hp2 (-1), qsym_neg_one' hab hp2, hc1]
  simp only [map_pow, map_neg, map_one]
  ring

/-- **The twist rule.** For `r` and `ν` prime to `c`: `g₄(rν, c) = conj((r/c)₄) g₄(ν, c)`. -/
theorem g4_twist' (hab : a ^ 2 + b ^ 2 = p) (hp2 : p ≠ 2) {r ν : GaussianInt}
    (hr : ¬ (⟨a, b⟩ : GaussianInt) ∣ r) (hν : ¬ (⟨a, b⟩ : GaussianInt) ∣ ν) :
    g4 ⟨a, b⟩ (r * ν) = conj (qsym ⟨a, b⟩ r) * g4 ⟨a, b⟩ ν := by
  obtain ⟨χ, hχ⟩ := exists_mulChar' hab hp2
  have hrν : ¬ (⟨a, b⟩ : GaussianInt) ∣ r * ν := by
    rw [dvd_iff_phi hab, map_mul]
    exact mul_ne_zero (fun h => hr ((dvd_iff_phi hab r).mpr h)) (fun h => hν ((dvd_iff_phi hab ν).mpr h))
  rw [g4_eq_gaussSum' hab hp2 χ hχ hrν, g4_eq_gaussSum' hab hp2 χ hχ hν,
    show 2 * (a : GaussianInt) * (r * ν) = r * (2 * a * ν) by ring, qsym_mul' hab hp2, map_mul]
  ring

theorem I_pow_mul_conj (k : ℕ) : I ^ k * conj (I ^ k) = 1 := by
  rw [map_pow, Complex.conj_I, ← mul_pow]
  simp

theorem not_dvd_of_phi (hab : a ^ 2 + b ^ 2 = p) {d : GaussianInt} (h : phi p a b hab d ≠ 0) :
    ¬ (⟨a, b⟩ : GaussianInt) ∣ d := fun h' => h ((dvd_iff_phi hab d).mp h')

end Residue

/-! ## The pinned Gauss sums as class sums, for the actual objects -/

section ClassSums

variable {p : ℕ} [hp : Fact p.Prime] {a b : ℤ}

/-- Common facts for the two class-sum identities. -/
private theorem pinned_setup (hab : a ^ 2 + b ^ 2 = p) (hp8 : p % 8 = 5) (χ : MulChar (ZMod p) ℂ)
    (hχ : ∀ n : ℤ, χ n = qsym ⟨a, b⟩ n) (hpin : qsym ⟨a, b⟩ 2 = I)
    (hrec : qsym ⟨a, b⟩ a = I ^ ((p - 1) / 4 + 1)) :
    p ≠ 2 ∧ (p - 1) / 4 = 2 * ((p - 5) / 8) + 1 ∧
      gaussSum χ ZMod.stdAddChar = I * I ^ (2 * ((p - 5) / 8) + 1 + 1) * g4 ⟨a, b⟩ 1 := by
  have hp2 : p ≠ 2 := by omega
  have hQ : (p - 1) / 4 = 2 * ((p - 5) / 8) + 1 := by omega
  refine ⟨hp2, hQ, ?_⟩
  have h1 : ¬ (⟨a, b⟩ : GaussianInt) ∣ 1 :=
    not_dvd_of_phi hab (by rw [map_one]; exact one_ne_zero)
  rw [g4_eq_gaussSum' hab hp2 χ hχ h1, mul_one, qsym_mul' hab hp2, hpin, hrec, ← hQ, ← mul_assoc,
    show I * I ^ ((p - 1) / 4 + 1) = I ^ ((p - 1) / 4 + 2) by ring, I_pow_mul_conj, one_mul]

theorem sqrt_p_ne_zero : ((Real.sqrt p : ℝ) : ℂ) ≠ 0 := by
  have : (0 : ℝ) < Real.sqrt p := Real.sqrt_pos.mpr (by exact_mod_cast hp.out.pos)
  exact_mod_cast this.ne'

omit hp in
theorem conj_unit (a b : ℤ) :
    conj ((((⟨a, b⟩ : GaussianInt)) : ℂ) / ((Real.sqrt p : ℝ) : ℂ)) =
      (((⟨a, -b⟩ : GaussianInt)) : ℂ) / ((Real.sqrt p : ℝ) : ℂ) := by
  rw [map_div₀, Complex.conj_ofReal, ← GaussianInt.toComplex_star, Zsqrtd.star_mk]

/-- **The first class-sum identity, for the actual Gauss sums.** Let `p ≡ 5 (mod 8)` be prime,
`ϖ = a + bi` with `a² + b² = p`, pinned by `(2/ϖ)₄ = i`, with `(a/ϖ)₄ = i^(Q+1)`, `Q = (p - 1)/4` (the
value given by quartic reciprocity), and `χ` the character of `ZMod p` induced by `(·/ϖ)₄`. For an
integer `m` prime to `p`, `ν = -i m³` and every `n`, with `τ̂ = τ(χ)/√p`, `g̃ = g₄/√p` and
`ϖ/|ϖ| = ϖ/√p`:
`τ̂ (ϖ/√p)ⁿ (m/ϖ)₄ = -½ ∑_{c ∈ {ϖ, ϖ̄}} (g̃(ν, c) - i g̃(8ν, c)) (c/√p)ⁿ`. -/
theorem class_sum_first' (hab : a ^ 2 + b ^ 2 = p) (hp8 : p % 8 = 5) (χ : MulChar (ZMod p) ℂ)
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
  obtain ⟨hp2, hQ, hdict⟩ := pinned_setup hab hp8 χ hχ hpin hrec
  set k := (p - 5) / 8
  set S : ℂ := (Real.sqrt p : ℂ)
  have hS : S ≠ 0 := sqrt_p_ne_zero
  have hSc : conj S = S := Complex.conj_ofReal _
  set ν : GaussianInt := ⟨0, -1⟩ * m ^ 3
  have hφm : phi p a b hab m ≠ 0 := by
    rw [phi_intCast]
    exact fun h => hm ((ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp h)
  have hφmi : phi p a b hab ⟨0, -1⟩ ≠ 0 := by
    rw [phi_apply]; simp [iota_ne_zero hab]
  have hφ2 : phi p a b hab 2 ≠ 0 := by rw [map_ofNat]; exact two_ne_zero_zmod hp2
  have hφ8 : phi p a b hab 8 ≠ 0 := by
    rw [show (8 : GaussianInt) = 2 * 2 * 2 by norm_num, map_mul, map_mul]
    exact mul_ne_zero (mul_ne_zero hφ2 hφ2) hφ2
  have hφm3 : phi p a b hab (m ^ 3) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hφm
  have hφν : phi p a b hab ν ≠ 0 := by rw [map_mul]; exact mul_ne_zero hφmi hφm3
  have h1 : ¬ (⟨a, b⟩ : GaussianInt) ∣ 1 := not_dvd_of_phi hab (by rw [map_one]; exact one_ne_zero)
  have hstarν : -star ν = ν := by
    simp only [ν, star_mul', star_pow, star_intCast]
    ext <;> simp
  have hstar8ν : -star (8 * ν) = 8 * ν := by
    have h8s : star (8 * ν) = 8 * star ν := by
      rw [star_mul', show star (8 : GaussianInt) = 8 by rfl]
    rw [h8s, show -(8 * star ν) = 8 * -star ν by ring, hstarν]
  have hsν : ¬ (⟨a, b⟩ : GaussianInt) ∣ star ν := by
    rw [← dvd_neg, hstarν]; exact not_dvd_of_phi hab hφν
  have hs8ν : ¬ (⟨a, b⟩ : GaussianInt) ∣ star (8 * ν) := by
    rw [← dvd_neg, hstar8ν, dvd_iff_phi hab, map_mul]; exact mul_ne_zero hφ8 hφν
  have hmi : g4 ⟨a, b⟩ ⟨0, -1⟩ = conj ((-1) ^ (2 * k + 1) * I ^ (2 * k + 1)) * g4 ⟨a, b⟩ 1 := by
    rw [← mul_one (⟨0, -1⟩ : GaussianInt), g4_twist' hab hp2 (not_dvd_of_phi hab hφmi) h1,
      show (⟨0, -1⟩ : GaussianInt) = -1 * ⟨0, 1⟩ by ext <;> simp, qsym_mul' hab hp2,
      qsym_neg_one' hab hp2, qsym_I' hab hp2, hQ]
  have hν3 : g4 ⟨a, b⟩ ν = conj (qsym ⟨a, b⟩ m ^ 3) * g4 ⟨a, b⟩ ⟨0, -1⟩ := by
    rw [show ν = m ^ 3 * ⟨0, -1⟩ by simp only [ν]; ring,
      g4_twist' hab hp2 (not_dvd_of_phi hab hφm3) (not_dvd_of_phi hab hφmi), pow_succ, pow_two,
      qsym_mul' hab hp2, qsym_mul' hab hp2, pow_succ, pow_two]
  have h8 : g4 ⟨a, b⟩ (8 * ν) = conj (I ^ 3) * g4 ⟨a, b⟩ ν := by
    rw [g4_twist' hab hp2 (not_dvd_of_phi hab hφ8) (not_dvd_of_phi hab hφν),
      show (8 : GaussianInt) = 2 * 2 * 2 by norm_num, qsym_mul' hab hp2, qsym_mul' hab hp2, hpin]
    ring_nf
  have hb1 : g4 ⟨a, -b⟩ ν = conj (g4 ⟨a, b⟩ ν) := by rw [g4_star' hab hp2 hsν, hstarν]
  have hb8 : g4 ⟨a, -b⟩ (8 * ν) = conj ((-I) ^ 3) * g4 ⟨a, -b⟩ ν := by
    rw [g4_star' hab hp2 hs8ν, hstar8ν, h8, hb1, map_mul]
    simp only [map_pow, map_neg, Complex.conj_I, neg_neg]
  have := reduce_first' k n (gaussSum χ ZMod.stdAddChar / S) ((((⟨a, b⟩ : GaussianInt)) : ℂ) / S)
    (qsym ⟨a, b⟩ m) (g4 ⟨a, b⟩ 1 / S) (g4 ⟨a, b⟩ ⟨0, -1⟩ / S) (g4 ⟨a, b⟩ ν / S)
    (g4 ⟨a, b⟩ (8 * ν) / S) (g4 ⟨a, -b⟩ ν / S) (g4 ⟨a, -b⟩ (8 * ν) / S)
    (qsym_pow_four hab hp2 hφm)
    (by rw [hdict]; ring) (by rw [hmi]; ring) (by rw [hν3]; ring) (by rw [h8]; ring)
    (by rw [hb1, map_div₀, hSc]) (by rw [hb8]; ring)
  rw [this, conj_unit]

/-- **The second class-sum identity, for the actual Gauss sums.** Under the hypotheses of
`class_sum_first`, with `η(p) = (-1)^((p - 5)/8)`:
`η(p) Re(τ̂ (ϖ/√p)ⁿ) = (1/2i) ∑_{c ∈ {ϖ, ϖ̄}} g̃(1, c) (c/√p)ⁿ`. -/
theorem class_sum_second' (hab : a ^ 2 + b ^ 2 = p) (hp8 : p % 8 = 5) (χ : MulChar (ZMod p) ℂ)
    (hχ : ∀ n : ℤ, χ n = qsym ⟨a, b⟩ n) (hpin : qsym ⟨a, b⟩ 2 = I)
    (hrec : qsym ⟨a, b⟩ a = I ^ ((p - 1) / 4 + 1)) (n : ℤ) :
    (((-1) ^ ((p - 5) / 8) *
        (gaussSum χ ZMod.stdAddChar / (Real.sqrt p : ℂ) *
          ((((⟨a, b⟩ : GaussianInt)) : ℂ) / (Real.sqrt p : ℂ)) ^ n).re : ℝ) : ℂ) =
      1 / (2 * I) *
        (g4 ⟨a, b⟩ 1 / (Real.sqrt p : ℂ) * ((((⟨a, b⟩ : GaussianInt)) : ℂ) / (Real.sqrt p : ℂ)) ^ n +
          g4 ⟨a, -b⟩ 1 / (Real.sqrt p : ℂ) *
            ((((⟨a, -b⟩ : GaussianInt)) : ℂ) / (Real.sqrt p : ℂ)) ^ n) := by
  obtain ⟨hp2, hQ, hdict⟩ := pinned_setup hab hp8 χ hχ hpin hrec
  set k := (p - 5) / 8
  set S : ℂ := (Real.sqrt p : ℂ)
  have hSc : conj S = S := Complex.conj_ofReal _
  have h1 : ¬ (⟨a, b⟩ : GaussianInt) ∣ 1 := not_dvd_of_phi hab (by rw [map_one]; exact one_ne_zero)
  have hm1 : ¬ (⟨a, b⟩ : GaussianInt) ∣ -1 :=
    not_dvd_of_phi hab (by rw [map_neg, map_one]; exact neg_ne_zero.mpr one_ne_zero)
  have htw : g4 ⟨a, b⟩ (-1) = conj ((-1) ^ (2 * k + 1)) * g4 ⟨a, b⟩ 1 := by
    rw [← mul_one (-1 : GaussianInt), g4_twist' hab hp2 hm1 h1, qsym_neg_one' hab hp2, hQ]
  have hbar : g4 ⟨a, -b⟩ 1 = conj (g4 ⟨a, b⟩ (-1)) := by
    rw [g4_star' hab hp2 (by simpa using h1)]
    simp
  have := reduce_second' k n (gaussSum χ ZMod.stdAddChar / S) ((((⟨a, b⟩ : GaussianInt)) : ℂ) / S)
    (g4 ⟨a, b⟩ 1 / S) (g4 ⟨a, b⟩ (-1) / S) (g4 ⟨a, -b⟩ 1 / S)
    (by rw [hdict]; ring) (by rw [htw]; ring) (by rw [hbar, map_div₀, hSc])
  rw [this, conj_unit]

end ClassSums

end QuarticGauss
