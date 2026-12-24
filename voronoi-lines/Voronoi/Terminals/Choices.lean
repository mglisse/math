import Voronoi.Terminals.Separate

/-!
# First and last choices in an ordered set of edges
-/

namespace Voronoi.Terminals

open Finset Fast Homogeneous Cohesion
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}
variable {lo hi : Bool → α → α} {Y : Bool → α → Finset α} {L : Bool → Finset ι}
variable {δ : Type} {Z : Bool → α → δ}

/-- The order on edges can be arbitrary away from the incident pairs.
All choices below are made in a single star. -/
theorem ends (s : Strict S P) (t : ∀ ⦃x y⦄, x ≠ y → P x y ∨ P y x)
    (u : S.Nonempty) :
    ∃ x ∈ S, ∃ y ∈ S, ∀ e ∈ S, (x = e ∨ P x e) ∧ (e = y ∨ P e y) := by
  let rank (x : α) := (S.filter fun y => P y x).card
  have up ⦃x y⦄ (a : x ∈ S) (b : y ∈ S) (r : P x y) : rank x < rank y := by
    refine card_lt_card ⟨?_,fun sub => ?_⟩
    · intro z m
      obtain ⟨v,l⟩ := mem_filter.mp m
      exact mem_filter.mpr ⟨v,s.step v a b l r⟩
    have z := sub (mem_filter.mpr ⟨a,r⟩)
    exact s.diff a (mem_filter.mp z).2
  obtain ⟨x,a,m⟩ := S.exists_min_image rank u
  obtain ⟨y,b,n⟩ := S.exists_max_image rank u
  refine ⟨x,a,y,b,fun e l => ⟨?_,?_⟩⟩
  · exact or_iff_not_imp_left.mpr fun ne =>
      (t ne).resolve_right (fun v => (up l a v).not_ge (m e l))
  exact or_iff_not_imp_left.mpr fun ne =>
    (t ne).resolve_right (fun v => (up b l v).not_ge (n e l))

def next (U : Bool → α → γ) (F : Finset α) (P : α → α → Prop) (a : Bool) (x : α) :=
  F.filter fun y => U a x = U a y ∧ P x y

theorem inside (U : Bool → α → γ) (F : Finset α) (P : α → α → Prop) (a : Bool) (x : α) :
    next U F P a x ⊆ F := filter_subset ..

end
end Voronoi.Terminals
