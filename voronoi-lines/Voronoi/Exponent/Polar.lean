import Voronoi.Exponent.LargeDiameter
import Voronoi.Exponent.Localized

/-!
# The angular test in the form needed by the count

The test need only cover the graph of pairs having both endpoints
small relative to the horizontal query size, with a witness in each
of the given angular intervals. The witnesses are actual marks.
-/

namespace Voronoi.Exponent.Nearest.Polar

open Count Budget Height

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {q b : ℕ} {S : Sample E χ} {N : E} {δ : ℝ}

noncomputable def β (S : Sample E χ) (N : E) (i : Finset S.label) :=
  ‖h N (S.X i)‖ / z N (S.X i)

structure Witness (S : Sample E χ) (N : E) (δ : ℝ) (i : Finset S.label)
    (x y : S.label) : Prop where
  hit : S.Hit i x y
  height : 0 < z N (S.X i)
  pos : 0 < β S N i
  cap : β S N i ≤ δ
  small : ∀ a, a = x ∨ a = y → ‖S.Q i a‖ ≤ δ*‖h N (S.X i)‖

theorem Witness.symm {i : Finset S.label} {x y : S.label} (w : Witness S N δ i x y) :
    Witness S N δ i y x :=
  ⟨w.hit.symm,w.height,w.pos,w.cap,fun _ e => w.small _ e.symm⟩

def Across (S : Sample E χ) (N : E) (δ : ℝ) (a c : Fin b → ℝ) (x y : S.label) : Prop :=
  ∀ t, ∃ i, Witness S N δ i x y ∧ β S N i ∈ Set.Icc (a t) (c t)

structure Test (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (q : ℕ)
    (χ : Option ℕ := none) where
  δ : ℝ
  pos : 0 < δ
  small : δ ≤ 1
  K : ℝ
  large : 2 ≤ K
  b : ℕ
  l : ℕ
  many : 1 ≤ b
  cover : ∀ (S : Sample E χ) (N : E), ‖N‖ = 1 →
    ∀ a c : Fin b → ℝ, (∀ t, 0 < a t) → (∀ t, a t ≤ c t) →
    (∀ ⦃t u⦄, t < u → K*c t ≤ a u) →
    Sparse Finset.univ (Across S N δ a c) q (l*levels S.n)

namespace Test

variable (p : Test E q χ)

/-- A bound for the actual sample being tested. This also lets a
stronger angular estimate be used without a rank partition. -/
def Controls (S : Sample E χ) (l : ℕ) :=
  ∀ (N : E), ‖N‖ = 1 →
    ∀ a c : Fin p.b → ℝ, (∀ t, 0 < a t) → (∀ t, a t ≤ c t) →
    (∀ ⦃t u⦄, t < u → p.K*c t ≤ a u) →
    Sparse Finset.univ (Across S N p.δ a c) q l

noncomputable def width := 100+32*201/p.δ

theorem large_width : 100 ≤ p.width := by
  have := p.pos
  exact le_add_of_nonneg_right (by positivity)

theorem enough : 32*201 ≤ p.δ*p.width := by
  have h := p.pos
  rw [width,mul_add,mul_div_cancel₀ _ h.ne']
  linarith

end Test

end Voronoi.Exponent.Nearest.Polar
