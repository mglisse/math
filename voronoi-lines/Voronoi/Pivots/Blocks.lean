import Voronoi.Pivots.Labels

/-!
# One comparison point for each binary threshold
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
open Repetition (row mid)

def above (S : Finset α) (R : α → ℕ) (u : ℕ) :=
  S.filter fun x => u < R x

def gate (S : Finset α) (R : α → ℕ) (u : ℕ) :=
  if a : (above S R u).Nonempty then
    {(exists_min_image _ R a).choose} else (∅ : Finset α)

theorem gate_size (S : Finset α) (R : α → ℕ) (u : ℕ) : (gate S R u).card ≤ 1 := by
  unfold gate
  split <;> simp

theorem gate_sub (S : Finset α) (R : α → ℕ) (u : ℕ) : gate S R u ⊆ S := by
  unfold gate
  split
  · rename_i h
    exact singleton_subset_iff.mpr (mem_filter.mp (exists_min_image _ R h).choose_spec.1).1
  exact empty_subset _

theorem cross (h : y ∈ S) (p : u < R y) :
    ∃ z ∈ gate S R u, u < R z ∧ R z ≤ R y := by
  have v : y ∈ above S R u := mem_filter.mpr ⟨h,p⟩
  have n : (above S R u).Nonempty := ⟨_,v⟩
  rw [gate,dif_pos n]
  have r := (exists_min_image _ R n).choose_spec
  exact ⟨_,mem_singleton_self _,(mem_filter.mp r.1).2,r.2 _ v⟩

end
end Voronoi.Pivots
