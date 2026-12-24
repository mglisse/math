import Voronoi.Terminals.Descent

/-!
# One pair of paths tests a whole length
-/

namespace Voronoi.Extremes

open Finset Fast Homogeneous Cohesion Terminals
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}
variable {lo hi : Bool → α → α} {Y : Bool → α → Finset α} {L : Bool → Finset ι}
variable {δ : Type} {Z : Bool → α → δ}

def Request (U : Bool → α → γ) (F : Finset α) (P : α → α → Prop)
    (M : ℕ) (e : α) (a : Bool) (n : ℕ) (c : α → ℕ) :=
  c e ≤ M ∧ ∀ ⦃f g⦄, Arm U F P e a n f → Arm U F P e (!a) (n+1) g → c f < c g

theorem one (p : Basis V E W D P k h M)
    (u : Ready V E U F W D P (h+1)) (l : e ∈ F) (t : n ≤ h) (a : Bool) :
    (W.filter (fun i => ¬Request U F P M e a n (D i))).card ≤ k := by
  obtain ⟨_,_,x⟩ := u n (by omega)
  obtain ⟨_,_,y⟩ := u (n+1) (by omega)
  refine le_of_not_gt fun many => ?_
  obtain ⟨j,b,r,g⟩ := p.witness t (x.right l a) (y.left l (!a)) (filter_subset ..) many
  obtain ⟨w,z⟩ := mem_filter.mp b
  exact z ⟨g,fun _ _ l m => lt_of_le_of_lt (x.covers l w).2 (r.trans_le (y.covers m w).1)⟩

def good (U : Bool → α → γ) (F : Finset α) (P : α → α → Prop)
    (M : ℕ) (e : α) (t : ℕ) (c : α → ℕ) :=
  ∀ n < t, ∀ a, Request U F P M e a n c

end
end Voronoi.Extremes
