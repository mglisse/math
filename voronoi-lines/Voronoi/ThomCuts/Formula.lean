import Voronoi.ThomCuts.Fibers

/-!
# Semialgebraic membership and boundedness of the unions
-/

namespace Voronoi.ThomCuts

open Finset RealAlgebra RealAlgebra.Context Polynomial
open scoped Classical
noncomputable section

variable {A B W R : Type*} [CommRing R] {D : Context B W R}
variable {t x y : B → W → ℝ} {S : Set ℝ} {u z : ℝ} {m n : ℕ}

variable (U : Finset (Ring2 A)) (a : B → A) (J : B → Set (Index U))

theorem inside (p : D.scalar t) (q : D.scalar x) :
    D.formula (fun b w => x b w ∈ zone U (a b) (J b) (t b w)) := by
  let g (b : B) (_ : W) := Pi.evalRingHom (fun _ : A => ℝ) (a b)
  have f : ∀ P, D.scalar (fun b w => g b w P) := fun P => D.scalar_const (fun b => P (a b))
  have s := read_poly g f p
  let j (b : B) (w : W) := up (g b w) (t b w)
  exact read_signs (fun b w => up (j b w) (x b w)) U (read_poly j s q) (fun b v => v ∈ J b)

theorem above (p : D.scalar t) (q : D.scalar x) :
    D.formula (fun b w => ceilingOf (zone U (a b) (J b) (t b w)) (x b w)) := by
  apply formula.forall_real
  exact (inside U a J p.lift D.last).imp (D.last.le q.lift)

theorem bounded (p : D.scalar t) :
    D.formula (fun b w => valid (zone U (a b) (J b) (t b w))) := by
  apply formula.and
  · apply formula.exists_real
    exact inside U a J p.lift D.last
  have v : D.formula (fun b w => ∃ z, ceilingOf (zone U (a b) (J b) (t b w)) z) := by
    apply formula.exists_real
    exact above U a J p.lift D.last
  refine v.congr fun b w => ⟨?_,?_⟩
  · rintro ⟨z,l⟩
    exact ⟨z,fun _ => l _⟩
  rintro ⟨z,l⟩
  exact ⟨z,fun _ h => l h⟩

end
end Voronoi.ThomCuts
