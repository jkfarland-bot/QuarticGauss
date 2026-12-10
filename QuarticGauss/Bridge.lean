module

public import QuarticGauss.SplitPrime
public import QuarticGauss.Reciprocity.Main

@[expose] public section

/-!
# The value of `(a/c)₄` from quartic reciprocity

`qsym` is the complex image of the symbol `Reciprocity.qres` of the Reciprocity development, which
proves `(a/c)₄ = i^((p-1)/4 + 1)` for `c = a + bi` primary of prime norm `p ≡ 5 (mod 8)`. The
class-sum theorems then hold for primary `c` with no hypothesis on `(a/c)₄`.
-/

noncomputable section

open Complex

namespace QuarticGauss

/-- `qsym` is `toComplex ∘ qres`. -/
theorem qsym_eq_qres (c d : GaussianInt) : qsym c d = ((Reciprocity.qres c d : GaussianInt) : ℂ) := by
  classical
  have hq : qexp c = Reciprocity.qexp c := rfl
  unfold qsym Reciprocity.qres
  rw [hq]
  split_ifs <;> simp [GaussianInt.toComplex_def]

/-- **The reciprocity value.** For `c = a + bi` with `a² + b² = p ≡ 5 (mod 8)` prime, `b` even and
`a ≡ 3 (mod 4)`: `(a/c)₄ = i^((p-1)/4 + 1)`. -/
theorem qsym_a_primary' {p : ℕ} [hp : Fact p.Prime] {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p)
    (hp8 : p % 8 = 5) (hb : 2 ∣ b) (ha3 : a % 4 = 3) :
    qsym ⟨a, b⟩ a = I ^ ((p - 1) / 4 + 1) := by
  rw [qsym_eq_qres, Reciprocity.qres_a_pinned' hp.out hab hp8 hb ha3, map_pow]
  simp [Reciprocity.gi, GaussianInt.toComplex_def]

/-- **Theorem A, first identity, for primary `c`.** As `class_sum_first`, with the reciprocity value
`(a/c)₄ = i^((p-1)/4 + 1)` proved from `b` even and `a ≡ 3 (mod 4)`. -/
theorem class_sum_first_primary' {p : ℕ} [hp : Fact p.Prime] {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hp8 : p % 8 = 5) (χ : MulChar (ZMod p) ℂ)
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
  exact class_sum_first' hab hp8 χ hχ hpin (qsym_a_primary' hab hp8 hb ha3) hm n

/-- **Theorem A, second identity, for primary `c`.** As `class_sum_second`, with the reciprocity value
proved from `b` even and `a ≡ 3 (mod 4)`. -/
theorem class_sum_second_primary' {p : ℕ} [hp : Fact p.Prime] {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hp8 : p % 8 = 5) (χ : MulChar (ZMod p) ℂ)
    (hχ : ∀ n : ℤ, χ n = qsym ⟨a, b⟩ n) (hpin : qsym ⟨a, b⟩ 2 = I)
    (hb : 2 ∣ b) (ha3 : a % 4 = 3) (n : ℤ) :
    (((-1) ^ ((p - 5) / 8) *
        (gaussSum χ ZMod.stdAddChar / (Real.sqrt p : ℂ) *
          ((((⟨a, b⟩ : GaussianInt)) : ℂ) / (Real.sqrt p : ℂ)) ^ n).re : ℝ) : ℂ) =
      1 / (2 * I) *
        (g4 ⟨a, b⟩ 1 / (Real.sqrt p : ℂ) * ((((⟨a, b⟩ : GaussianInt)) : ℂ) / (Real.sqrt p : ℂ)) ^ n +
          g4 ⟨a, -b⟩ 1 / (Real.sqrt p : ℂ) *
            ((((⟨a, -b⟩ : GaussianInt)) : ℂ) / (Real.sqrt p : ℂ)) ^ n) := by
  exact class_sum_second' hab hp8 χ hχ hpin (qsym_a_primary' hab hp8 hb ha3) n

end QuarticGauss
