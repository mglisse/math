import Voronoi.Inspections.Lists

/-!
# Controlling the size of the time alphabet
-/

namespace Voronoi.Inspections

open Finset Schedules
open scoped Classical
noncomputable section

variable {A F X Y : Type} {m i j n t B M r d s : ℕ}
variable {p : Plan A F m} {u v w : A × F}

theorem cap {K : Type} [LinearOrder K] [Fintype X] (f : X → ℕ → K) (m : ℕ) (x : X) (i : ℕ) :
    dates m f x i ≤ Fintype.card X * m := by
  unfold dates
  split
  · exact (card_filter_le _ _).trans_eq (by simp)
  · exact Nat.zero_le _

theorem timed (A : Type) [Fintype A] [AddCommGroup A] (r : ℕ) :
    ∃ (F : Type) (_ : Fintype F) (p : Plan A F (2^r)),
      Fintype.card (A × F) = growth (Fintype.card A) r ∧
        ∀ v i, p.visit v i ≤ Fintype.card (A × F) * 2^r := by
  cases r with
  | zero =>
    rw [pow_zero]
    refine ⟨Fin 1,inferInstance,initial A,by simp [growth],?_⟩
    exact cap (fun (_ : A × Fin 1) _ => (0:ℕ)) 1
  | succ r =>
    obtain ⟨F,_,_,e,⟨p⟩⟩ := plans A r
    rw [Nat.pow_succ']
    refine ⟨Next A F,inferInstance,p.double,?_,cap (reading p) _⟩
    simp only [Next,Words,Fintype.card_prod,Fintype.card_fun,← mul_assoc,e,growth]

end
end Voronoi.Inspections
