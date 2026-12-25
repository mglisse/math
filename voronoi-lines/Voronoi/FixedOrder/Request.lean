import Voronoi.Screen.Induction
import Voronoi.Extremes.Single

/-!
# One request at one edge on the graph of that layer
-/

namespace Voronoi.FixedOrder

open Finset Fast Homogeneous Cohesion Pivots Screen
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}
variable {lo hi : Bool → α → α}
variable {H K R B : α → Finset ι} {l u : Bool → α → α} {t v w : ℕ}

open Extremes (Request good)

theorem one (p : Basis V E W D P k h M)
    (u : Ready V E F W D P H (h+1)) (l : e ∈ F) (t : n ≤ h) (a : Bool) :
    (W.filter (fun i => ¬Request V (active F H i) P M e a n (D i))).card ≤ k := by
  obtain ⟨_,_,x⟩ := u n (by omega)
  obtain ⟨_,_,y⟩ := u (n+1) (by omega)
  refine le_of_not_gt fun many => ?_
  obtain ⟨j,b,r,g⟩ := p.witness t (x.upper l a) (y.lower l (!a)) (filter_subset ..) many
  obtain ⟨w,z⟩ := mem_filter.mp b
  exact z ⟨g,fun _ _ l m => lt_of_le_of_lt (x.covers w l).2 (r.trans_le (y.covers w m).1)⟩

def works (V : Bool → α → β) (F : Finset α) (H : α → Finset ι)
    (D : ι → α → ℕ) (P : α → α → Prop) (h M : ℕ) (e : α) (i : ι) :=
  i ∉ H e ∧ good V (active F H i) P M e (h+1) (D i)

def allowance (h k t : ℕ) := (h+1)*per t k + (h+1)*(2*k)

end
end Voronoi.FixedOrder
