import Voronoi.Screen.Cover

/-!
# The cost per length is additive
-/

namespace Voronoi.Screen

open Finset Fast Homogeneous Cohesion Pivots
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}
variable {lo hi : Bool → α → α}
variable {H K R B : α → Finset ι} {l u : Bool → α → α} {t v w : ℕ}

theorem budget (p : Budget F H m) (r : Budget F R v) (b : Budget F B v)
    (s : G ⊆ F) (z : Reserved V F G P l u) :
    Budget G (more H R B l u) (m+6*v) := by
  intro x h
  have y (a) := z a x h
  have q (a) : l a x ∈ F := (mem_filter.mp (y a).1).1
  have w (a) : u a x ∈ F := (mem_filter.mp (y a).2.1).1
  unfold more
  refine (card_union_le ..).trans (Nat.add_le_add (p x (s h)) ((card_union_le ..).trans ?_))
  rw [show 6*v = (v+v+v)+(v+v+v) by omega]
  exact Nat.add_le_add
    ((card_union_le ..).trans (Nat.add_le_add
      ((card_union_le ..).trans (Nat.add_le_add (r _ (s h)) (r _ (q false)))) (r _ (q true))))
    ((card_union_le ..).trans (Nat.add_le_add
      ((card_union_le ..).trans (Nat.add_le_add (b _ (s h)) (b _ (w false)))) (b _ (w true))))

theorem no_more (c : j ∉ more H R B l u x) (a : Bool) :
    j ∉ R x ∧ j ∉ R (l a x) ∧ j ∉ B x ∧ j ∉ B (u a x) := by
  simp only [more,mem_union,not_or] at c
  cases a <;> tauto

end
end Voronoi.Screen
