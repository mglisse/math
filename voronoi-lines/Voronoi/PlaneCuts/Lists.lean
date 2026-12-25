import Voronoi.PlaneCuts.Choices

/-!
# Only the observation heights and admissible tracks may vary
-/

namespace Voronoi.PlaneCuts

open Finset Log Exponent Exponent.Nearest LiftedSlice ThomCuts
open scoped Classical
noncomputable section

variable {α β ι : Type} {v w : α → β} {S : Finset α} {x y : ℝ} {e f : α}
variable {n m k h : ℕ} {a : Layer v w R3} {R : ι → Layer v w R3}
variable {G : Gate R3} {A : β → Site R3} {s : β → Bool} {H : ι → ℝ}
variable {C : Choices (possible (n:=4)) n m}

variable [LinearOrder α]

structure Common (R : ι → Layer v w R3) (G : Gate R3) (A : β → Site R3)
    (s : β → Bool) (H : ι → ℝ) : Prop where
  gate : ∀ i, (R i).G = G
  sites : ∀ i, (R i).A = A
  signs : ∀ i, (R i).s = s
  last : ∀ i, (R i).H = H i

def menu (C : Choices (possible (n:=4)) n m) (q : Common R G A s H) :
    Menu (fun i => place C (R i)) H (Bool × Fin n) m where
  entry p j := C.cut (arg v w G A s p j.1) j.2
  code i := index C (R i)
  value i p := by
    rw [read,q.gate i,q.sites i,q.signs i,q.last i]
  compare _ _ _ _ := C.small ..

end
end Voronoi.PlaneCuts
