import Voronoi.Pivots.Blocks

/-!
# Every pair of positions shares a pivot lying between them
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

def list (S : Finset α) (R : α → ℕ) (t : ℕ) (x : α) : Finset α :=
  (range t).biUnion fun i => gate S R (mid i (row i (R x)))

theorem size (S : Finset α) (R : α → ℕ) (t : ℕ) (x : α) : (list S R t x).card ≤ t := by
  apply card_biUnion_le.trans
  have v := sum_le_sum (s := range t) (f := fun i =>
    (gate S R (mid i (row i (R x)))).card) (g := fun _ => 1) (fun _ _ => gate_size ..)
  simpa using v

theorem sub (S : Finset α) (R : α → ℕ) (t : ℕ) (x : α) : list S R t x ⊆ S := by
  intro z h
  obtain ⟨_,_,u⟩ := mem_biUnion.mp h
  exact gate_sub _ _ _ u

theorem shared (h : y ∈ S) (p : R x < R y) (b : R y < 2^t) :
    ∃ z ∈ list S R t x, z ∈ list S R t y ∧ R x ≤ R z ∧ R z ≤ R y := by
  have d := Synchrony.divides p
  have m := mem_range.mpr (d.before b p)
  obtain ⟨z,l,r,u⟩ := cross h (R:=R) d.2.2
  rw [← d.1] at r
  refine ⟨_,mem_biUnion.mpr ⟨_,m,?_⟩,mem_biUnion.mpr ⟨_,m,l⟩,d.2.1.trans r.le,u⟩
  rw [d.1]
  exact l

end
end Voronoi.Pivots
