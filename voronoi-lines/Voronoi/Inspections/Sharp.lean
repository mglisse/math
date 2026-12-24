import Voronoi.Inspections.Local

/-!
# A lower bound for synchronization without using proposal lists
-/

namespace Voronoi.Inspections

open Finset Schedules
open scoped Classical
noncomputable section

variable {A F X Y : Type} {m i j n t B M r d s : ℕ}
variable {p : Plan A F m} {u v w : A × F}

open Towers

theorem local_example (pd : 0 < d) (r : ℕ) (low : growth d r * 2^r ≤ M) :
    ∃ (X : Type) (_ : Fintype X) (E : X → X → Prop) (time : X → ℕ → ℕ),
      Fintype.card X = growth d r ∧ Local (2^r) d M E time := by
  letI : NeZero d := ⟨pd.ne'⟩
  obtain ⟨F,_,p,e,c⟩ := timed (Fin d) r
  rw [Fintype.card_fin] at e
  have pos := (Density.growth_pos pd r).trans_eq e.symm
  have b (v i) := (c v i).trans ((Nat.mul_le_mul_right _ e.le).trans low)
  exact ⟨_,_,mates p.link,p.visit,e,pos,by simpa only [Fintype.card_fin] using total p,
    b,fun _ _ _ _ _ h g k j => p.separate h g k j,p.trees⟩

/-- Average degree four times the target, with an acyclic subgraph
whenever two steps are globally ordered. -/
theorem sharp (p r : ℕ) (ps : s ≤ p) (e : logStar p + 5 + r ≤ s) :
    ∃ (X : Type) (_ : Fintype X) (E : X → X → Prop) (time : X → ℕ → ℕ),
      Fintype.card X ≤ tower s ∧ Local (2^r) (4*2^2^p) (tower s) E time := by
  obtain ⟨X,z,E,f,y,h⟩ := local_example (Nat.pow_pos (by decide)) r (allows p r ps e)
  refine ⟨X,z,E,f,?_,?_⟩
  · rw [y]
    exact (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))).trans (allows p r ps e)
  rw [pow_add,show (2:ℕ)^2 = 4 by decide,mul_comm _ 4] at h
  exact h

end
end Voronoi.Inspections
