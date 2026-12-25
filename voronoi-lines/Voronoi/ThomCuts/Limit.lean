import Voronoi.ThomCuts.Formula

/-!
# Semialgebraic comparisons of two chosen boundaries
-/

namespace Voronoi.ThomCuts

open Finset RealAlgebra RealAlgebra.Context Polynomial
open scoped Classical
noncomputable section

variable {A B W R : Type*} [CommRing R] {D : Context B W R}
variable {t x y : B → W → ℝ} {S : Set ℝ} {u z : ℝ} {m n : ℕ}

variable (U : Finset (Ring2 A)) (a : B → A) (J : B → Set (Index U))

theorem at_tip (p : D.scalar t) (q : D.scalar x) :
    D.formula (fun b w => x b w = boundary U (a b) (J b) (t b w)) := by
  have v := bounded U a J p
  have u : D.formula (fun b w => ∀ z, ceilingOf (zone U (a b) (J b) (t b w)) z →
      x b w ≤ z) := by
    apply formula.forall_real
    exact (above U a J p.lift D.last).imp (q.lift.le D.last)
  exact ((v.imp ((above U a J p q).and u)).and (v.not.imp q.zero)).congr (fun _ _ => graph)

theorem comparison (a' : B → A) (J' : B → Set (Index U)) (p : D.scalar t) :
    D.formula (fun b w => boundary U (a b) (J b) (t b w) ≤
      boundary U (a' b) (J' b) (t b w)) := by
  have f : D.formula (fun b w => ∃ x y, x = boundary U (a b) (J b) (t b w) ∧
      y = boundary U (a' b) (J' b) (t b w) ∧ x ≤ y) := by
    apply formula.exists_real
    apply formula.exists_real
    exact (at_tip U a J p.lift.lift D.last.lift).and
      ((at_tip U a' J' p.lift.lift D.next.last).and (D.last.lift.le D.next.last))
  exact f.congr (by simp)

end
end Voronoi.ThomCuts
