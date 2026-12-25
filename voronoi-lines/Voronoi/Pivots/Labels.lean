import Voronoi.Cohesion.Pair
import Voronoi.Synchrony.Cuts

/-!
# Positions in a finite strict order
-/

namespace Voronoi.Pivots

open Finset Fast Homogeneous Cohesion
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}

variable {t l u : ℕ} {R : α → ℕ} {v : α → β} {H : α → Finset ι}

def pos (S : Finset α) (P : α → α → Prop) (x : α) := (S.filter fun y => P y x).card

theorem pos_lt (p : Strict S P) (a : x ∈ S) : pos S P x < S.card := by
  apply card_lt_card
  exact (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨_,a,fun m => p.diff a (mem_filter.mp m).2⟩

theorem pos_up (p : Strict S P) (a : x ∈ S) (b : y ∈ S) (r : P x y) :
    pos S P x < pos S P y := by
  refine card_lt_card ⟨?_,fun sub => ?_⟩
  · intro z m
    obtain ⟨v,l⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨v,p.step v a b l r⟩
  have z := sub (mem_filter.mpr ⟨a,r⟩)
  exact p.diff a (mem_filter.mp z).2

def Total (P : α → α → Prop) := ∀ ⦃x y⦄, x ≠ y → P x y ∨ P y x

theorem compare (p : Strict S P) (o : Total P) (a : x ∈ S) (b : y ∈ S)
    (h : pos S P x ≤ pos S P y) : x = y ∨ P x y :=
  or_iff_not_imp_left.mpr fun ne =>
    (o ne).resolve_right (fun v => (pos_up p b a v).not_ge h)

end
end Voronoi.Pivots
