import Voronoi.Markers.Select

/-!
# Summing the two accounts for marks on triples
-/

namespace Voronoi.Markers

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Rails Precision SpatialTree Portions ShortPairs Tables Beacons
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {a t : Finset S.label → ℝ}
variable {A B : Finset ↥S.M} {i j k l : ↥S.M} {n m h K D : ℕ}
variable {b : ↥S.M → ℕ} {x y z : ↥S.M → S.label} {r : ↥S.M → ℤ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {s u v : ↥S.M → Node f}
variable {U : Finset ((S.label × S.label) × Node f)}
variable {g : Frame R3} {o o' : Bool}

variable {o₁ o₂ : Bool} {L : ℕ}

def amount (K h L : ℕ) := (K+h)*(L+2*fee)

/-- All marks are accounted for once we can count a selection in which
nearby returns to a short pair have distinct bands and there is a signal
at each end between every two such visits. -/
theorem count (p : Column S a t A n b r x y z u g o o')
    (q : Column S a t A n b r y x z v g o₁ o₂)
    (left : Listed A U x z u) (right : Listed A U y z v)
    (single : UnitCost A b x y z K) (band : UnitCost A r x y z h)
    (paths : ∀ B ⊆ A, (∀ i ∈ B, ∀ k ∈ B, Link S t x y i k → r i = r k → i = k) →
      Signals S t B r x y (U.card*fee*3) → Signals S t B r y x (U.card*fee*3) →
        B.card ≤ U.card*L) :
    A.card ≤ U.card*amount K h L := by
  let d := Again S t A b r x y
  let T := A.filter d
  let V := A.filter fun i => ¬d i
  have t₀ : T ⊆ A := filter_subset _ _
  have v₀ : V ⊆ A := filter_subset _ _
  have t₁ (i) (w : i ∈ T) : Again S t A b r x y i := (mem_filter.mp w).2
  have v₁ (i) (w : i ∈ V) : ¬Again S t A b r x y i := (mem_filter.mp w).2
  have small (B) (w : Choice S t A B b r x y) : B.card ≤ U.card*L :=
    paths B w.sub w.gap (p.signals left w) (q.signals right w.flip)
  obtain ⟨B,h₁,l₁⟩ := by_band t₀ t₁
  obtain ⟨C,h₂,l₂⟩ := by_size v₀ v₁
  have l := (sum_all band t₀).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add (l₁.trans (small B h₁))
      (Nat.add_le_add (p.band_cost left t₀ t₁)
        (q.band_cost right t₀ (fun i hi => (t₁ i hi).flip)))))
  have u₀ := (sum_all single v₀).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add (l₂.trans (small C h₂))
      (Nat.add_le_add (p.index_cost left v₀) (q.index_cost right v₀))))
  have e : T.card + V.card = A.card := card_filter_add_card_filter_not d
  rw [← e]
  refine (Nat.add_le_add l u₀).trans_eq ?_
  unfold amount
  ring

end
end Voronoi.Markers
