import Voronoi.Guides.Count

/-!
# A repeated short pair with one close end cannot keep its midpoint
-/

namespace Voronoi.Annular

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Rails Precision SpatialTree Portions ShortPairs Tables Beacons Markers Guides Breadth Paths Copies
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {a t : Finset S.label → ℝ}
variable {A B : Finset ↥S.M} {i j k l : ↥S.M} {n m h K D : ℕ}
variable {b : ↥S.M → ℕ} {x y z : ↥S.M → S.label} {r : ↥S.M → ℤ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {s u v : ↥S.M → Node f}
variable {U : Finset ((S.label × S.label) × Node f)}
variable {g : Frame R3} {o o' : Bool}
variable {P Q W : Node f} {O : R3} {L : ℝ} {w : Node f → ℕ}
variable {c ε η R J : ℝ} {M q₀ l₀ n₀ D₀ : ℕ} {e : Bool} {π : ℕ → ℕ}
variable {F G : S.label → S.label → Prop} {W₀ : Chords.Table S n₀}
variable {B₀ : Stations.Data S.label} {I : Finset (S.label × S.label)}
variable {q : ↥S.M → Node f} {U₀ : Finset S.label} {P₀ : Angles χ}

open Midpoints
variable {X₁ X₂ Y₁ Y₂ : R3}

theorem difference (X₁ X₂ Y₁ Y₂ O : R3) :
    ‖Y₂-X₂‖ ≤ ‖X₂+Y₂-(X₁+Y₁)‖ + 2*dist X₂ O + dist X₁ O + dist Y₁ O := by
  simp only [dist_eq_norm]
  have e : Y₂-X₂ = (X₂+Y₂-(X₁+Y₁)) - ((X₂-O)+(X₂-O))+(X₁-O)+(Y₁-O) := by abel
  rw [e,two_mul]
  exact (norm_add_le ..).trans (add_le_add_left
    ((norm_add_le ..).trans (add_le_add_left
      ((norm_sub_le ..).trans (add_le_add_right (norm_add_le ..) _)) _)) _)

variable {u₁ u₂ : Finset S.label} {p₁ p₂ : S.label}

theorem escape (hit : S.Hit u₁ p₁ p₂)
    (gap : 201*length S u₁ p₁ p₂ ≤ length S u₂ p₁ p₂)
    (earlier : ∀ z, z = p₁ ∨ z = p₂ → dist (S.Q u₁ z) O ≤ 2*length S u₁ p₁ p₂)
    (late : TwoScales.Small S O (length S u₂ p₁ p₂) u₂ (TwoScales.head e p₁ p₂)) :
    length S u₂ p₁ p₂ < 2*‖motion S u₁ u₂ p₁ p₂‖ := by
  have x₁ := earlier _ (.inl rfl)
  have x₂ := earlier _ (.inr rfl)
  have pl := length_pos hit
  unfold motion
  unfold TwoScales.Small at late
  unfold ShortPairs.length at *
  cases e
  · have h := difference (S.Q u₁ p₁) (S.Q u₂ p₂) (S.Q u₁ p₂) (S.Q u₂ p₁) O
    rw [add_comm (S.Q u₂ p₂),norm_sub_rev (S.Q u₂ p₁)] at h
    change 100*dist (S.Q u₂ p₂) O ≤ _ at late
    linarith only [x₁,x₂,late,h,gap,pl]
  have h := difference (S.Q u₁ p₁) (S.Q u₂ p₁) (S.Q u₁ p₂) (S.Q u₂ p₂) O
  change 100*dist (S.Q u₂ p₁) O ≤ _ at late
  linarith only [x₁,x₂,late,h,gap,pl]

end
end Voronoi.Annular
