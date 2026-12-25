import Voronoi.ChangingRanks.Menus

/-!
# Restricting to the two ends of the overlap
-/

namespace Voronoi.ChangingRanks

open Finset Fast Compression Log Log.Cut Log.Cut.Overlap PlaneCuts
open scoped Classical
noncomputable section

variable {α β γ δ ι : Type} {h m k r b : ℕ} {a : Bool}
variable {X : ι → Measure β h} {B : Measure β h} {D : Data α ι h}
variable {v w : α → β} {H : ι → ℝ} {e f : α} {i : ι} {S T E : Finset α}
variable {W U : Finset ι} {p : ι → δ → ℝ}

open Alternation (roles tint tip Drawn)

def Ends.swap (z : Ends X H γ m) : Ends (fun i => (X i).swap) H γ m :=
  ⟨z.rl,z.rr,z.ll,z.lr⟩

def Ends.rev (z : Ends X H γ m) : Ends (fun i => (X i).rev) H γ m :=
  ⟨neg z.lr,neg z.ll,neg z.rr,neg z.rl⟩

def Ends.view (z : Ends X H γ m) (v w : α → β) (a : Bool) :
    Menu (fun i => tip (X i) v w a) H γ m := by
  cases a
  · exact pull z.lr v
  exact neg (pull z.rl w)

def Ends.id (z : Ends X H γ m) (v w : α → β) (e : α) (i : ι) : Bool → γ :=
  fun a => (z.view v w a).code i e

theorem fixed (z : Ends X H γ m) (j : Bool → γ)
    (u : ∀ e ∈ E, ∀ i ∈ W, z.id v w e i = j) (a : Bool) (x : e ∈ E) (l : i ∈ W) :
    tip (X i) v w a e = (z.view v w a).entry e (j a) (H i) := by
  rw [← u e x i l]
  exact (z.view v w a).value i e

end
end Voronoi.ChangingRanks
