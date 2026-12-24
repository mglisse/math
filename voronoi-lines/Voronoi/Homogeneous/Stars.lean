import Voronoi.Homogeneous.Several

/-!
# A large group of incident edges with a common pattern
-/

namespace Voronoi.Homogeneous

open Finset
open scoped Classical
noncomputable section

variable {α β ι : Type} {S T E F : Finset α} {R P : α → α → Prop}
variable {W J : Finset ι} {C : ι → α → α → Prop}
variable {m n h d b k i : ℕ} {a : Bool} {v : α → β} {V : Bool → α → β}
variable {e f g x y z : α}

structure Star (v : α → β) (E T : Finset α) : Prop where
  sub : T ⊆ E
  size : 1 < T.card
  center : ∀ ⦃x y⦄, x ∈ T → y ∈ T → v x = v y

theorem Star.enlarge (z : Star v F T) (u : F ⊆ E) : Star v E T :=
  ⟨z.sub.trans u,z.size,z.center⟩

def threshold (b m : ℕ) := (m+1)^(2^b)

theorem one (p : ∀ i ∈ W, Strict E (C i)) (hw : W.card ≤ b)
    (size : threshold b m * (E.image v).card < E.card) :
    ∃ T, Star v E T ∧ m < T.card ∧ ∃ J, Pattern C W J T := by
  obtain ⟨z,_,sz⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun x s => mem_image_of_mem v s) (n:=threshold b m) (s:=E) (t:=E.image v) (by rwa [mul_comm])
  obtain ⟨T,sub,h,k⟩ := upto (fun i a => (p i a).sub (filter_subset _ _)) hw sz
  refine ⟨T,⟨sub.trans (filter_subset ..),by omega,?_⟩,by omega,k⟩
  intro x y a l
  exact (mem_filter.mp (sub a)).2.trans (mem_filter.mp (sub l)).2.symm

/-- Each selected edge belongs to one named group.
The group is also the new vertex at this end. -/
def Named (v : α → β) (E F : Finset α) (C : ι → α → α → Prop) (W : Finset ι)
    (g : α → Finset α) := ∀ ⦃e⦄, e ∈ F →
  e ∈ g e ∧ Star v E (g e) ∧ ∃ J, Pattern C W J (g e)

def attach (g : α → Finset α) (T : Finset α) (e : α) := if e ∈ T then T else g e

theorem attach_card (g : α → Finset α) (F T : Finset α) :
    ((F ∪ T).image (attach g T)).card ≤ (F.image g).card+1 := by
  apply le_trans _ (card_insert_le T (F.image g))
  apply card_le_card
  intro x s
  obtain ⟨e,m,rfl⟩ := mem_image.mp s
  unfold attach
  split
  · exact mem_insert_self ..
  next t =>
    exact mem_insert_of_mem (mem_image_of_mem _ ((mem_union.mp m).resolve_right t))

end
end Voronoi.Homogeneous
