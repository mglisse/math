import Voronoi.Short.Terminal
import Voronoi.Log.Angular
import Voronoi.Exponent.AngularDecomposition

/-!
# Separated tests with independent costs
-/

namespace Voronoi.Short

open Finset Exponent Exponent.Count Nearest Budget Orders
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α β γ ι κ : Type} {s t r d n m k b h q j a L : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3 χ} {G : TestGraph S q} {N : R3}
variable {K H p ξ C c η δ M R : ℝ} {D : ℕ}

/-- A common test for motions of the feet. Its number of layers does
not depend on the graph parameter used later in the counting argument. -/
structure Motion (χ : Option ℕ := none) where
  need : ℕ
  price : ℕ → ℕ → ℕ
  slow : ∀ b, Slow (price b)
  cover : ∀ (q : ℕ) {S : Sample R3 χ} {F : S.label → S.label → Prop} {b : ℕ} {a z : Fin b → ℝ},
    need ≤ b → (∀ t, 0 ≤ a t) → (∀ t, a t ≤ z t) →
    (∀ ⦃t u⦄, t < u → 100*z t < a u) → (∀ ⦃x y⦄, F x y → LiftedSlice.Moves S a z x y) →
    Sparse univ F q (price b (levels S.n))

def Motion.test (V : Motion χ) (q : ℕ) : LiftedSlice.MovingTest R3 q 100 χ :=
  ⟨V.need,V.price,V.cover q⟩

/-- An angle comparison with its actual charge, before rounding it up
to a whole logarithm. -/
structure Angles (χ : Option ℕ := none) extends Log.Angle.Family R3 χ where
  labels : ℕ → ℕ
  slow : Slow labels
  bound : ∀ q S, (toFamily.atQ q).Controls S (labels (levels S.n))

def Angles.atQ (P : Angles χ) (q : ℕ) : Polar.Test R3 q χ := P.toFamily.atQ q

theorem flag_cost (V : Motion χ) (P : Angles χ) (n m : ℕ) :
    Slow (fun h => Flags.price (V.test 0) n m (P.labels h) h) :=
  ((Slow.const (m^n)).mul (V.slow n)).add ((Slow.const n).mul P.slow)

theorem small_cost (V : Motion χ) (P : Angles χ) (n : ℕ) :
    Slow (fun h => 2^n*(P.labels h + V.price (NearFoot.Cheap.span (P.atQ 0) (V.test 0)+1) h)) :=
  (Slow.const (2^n)).mul (P.slow.add (V.slow _))

end
end Voronoi.Short
