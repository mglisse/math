import Voronoi.Cohesion.Refine

/-!
# Two arms need only their own edges
-/

namespace Voronoi.Cohesion

open Finset Fast Homogeneous
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}

theorem support (l : Arm V E P e a n f) :
    ∃ S ⊆ E, S.card ≤ n+1 ∧ Arm V S P e a n f := by
  induction l with
  | start m => exact ⟨{_},singleton_subset_iff.mpr m,by simp,.start (mem_singleton_self _)⟩
  | @step e f g a n m x r t ih =>
    obtain ⟨S,u,k,w⟩ := ih
    refine ⟨insert e S,insert_subset m u,?_,.step (mem_insert_self ..) x r
      (w.mono (subset_insert ..))⟩
    exact (card_insert_le ..).trans (Nat.add_le_add_right k 1)

theorem small (l : Arm V E P e a n f) (r : Arm V E P e (!a) (n+1) g) (t : n ≤ h) :
    ∃ S ⊆ E, S.card ≤ 2*h+3 ∧ Arm V S P e a n f ∧ Arm V S P e (!a) (n+1) g := by
  obtain ⟨S,s,u,x⟩ := support l
  obtain ⟨T,w,v,y⟩ := support r
  exact ⟨S ∪ T,union_subset s w,(card_union_le S T).trans (by omega),
    x.mono subset_union_left,y.mono subset_union_right⟩

theorem read_order (g : Agrees V E W D P) (s : S ⊆ E) (w : j ∈ W)
    (l : Arm V S P e a n f) : Arm V S (earlier (D j)) e a n f :=
  l.replace fun _ _ _ a b => g.order w (s a) (s b)

end
end Voronoi.Cohesion
