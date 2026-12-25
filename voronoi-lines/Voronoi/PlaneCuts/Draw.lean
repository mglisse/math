import Voronoi.PlaneCuts.Data

/-!
# A uniform list for every order test on a common family of layers
-/

namespace Voronoi.PlaneCuts

open Finset Log Exponent Exponent.Nearest LiftedSlice ThomCuts
open scoped Classical
noncomputable section

variable {α β ι : Type} {v w : α → β} {S : Finset α} {x y : ℝ} {e f : α}
variable {n m k h : ℕ} {a : Layer v w R3} {R : ι → Layer v w R3}
variable {G : Gate R3} {A : β → Site R3} {s : β → Bool} {H : ι → ℝ}
variable {C : Choices (possible (n:=4)) n m}


variable [Fintype α] {i : ι} {z : α → ℝ}

def Tested (R : ι → Layer v w R3) (k : ℕ) :=
  ∀ S : Finset α, S.card ≤ 4 → ∀ U : Finset ι, k < U.card →
    ∃ i ∈ U, ∀ e ∈ S, Nonempty ((R i).Moves S e)

theorem tested (C : Choices (possible (n:=4)) n m) (q : Common R G A s H)
    (test : Tested R k) (size : (Fintype.card α)^2 ≤ 2^h) :
    ∃ D : Cut.Data α ι h, Cut.Good D v w univ k ∧ Nonempty (Menu D.p H (Bool × Fin n) m) := by
  letI : LinearOrder α := LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective
  refine ⟨data C R size,?_,⟨menu C q⟩⟩
  intro T _ small U hu
  obtain ⟨i,hi,paths⟩ := test T small U hu
  obtain ⟨d⟩ := (R i).drawing T paths
  obtain ⟨z,l,a,b⟩ := d.success
  exact ⟨i,hi,z,realize C size l,a,b⟩

end
end Voronoi.PlaneCuts
