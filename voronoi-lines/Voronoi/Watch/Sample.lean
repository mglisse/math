import Voronoi.Watch.Balance

/-!
# Spheres at original marks, including marks with extra ties
-/

namespace Voronoi.Watch

open Exponent Exponent.Count Nearest ContactOrder
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X Y Z N T U P : R3}
variable {r s b B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ}

variable {χ : Option ℕ} {S : Sample R3 χ} {i : Finset S.label} {x y : S.label}

def atMark (m : i ∈ S.M) (h : x ∈ i) : Sphere (S.L x) where
  q := S.Q i x
  n := normal S i x
  r := S.r i
  onLine := by simp [Sample.Q,Site.foot]
  orth := normal_orth ..
  unit := norm_normal m h
  pos := S.positive_r _ m

theorem at_center (m : i ∈ S.M) (h : x ∈ i) : (atMark m h).center = S.X i :=
  (ContactOrder.center m x).symm

theorem at_safe (m : i ∈ S.M) (h : x ∈ i) (y : S.label) :
    (atMark m h).Safe (S.L y) := by
  rw [Sphere.Safe,at_center]
  change S.s.radius i ≤ _
  rw [← (S.s.mark _ m).radius _ h]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Site.distance,Site.distance]
  linarith only [(S.s.mark _ m).wins.win h y]

theorem at_tied (m : i ∈ S.M) (h : x ∈ i) (g : y ∈ i) :
    (atMark m h).Tied (S.L y) := by
  rw [Sphere.Tied,at_center]
  exact ((S.s.mark _ m).radius _ g).symm

theorem at_length (m : i ∈ S.M) (h : x ∈ i) (y : S.label) :
    (atMark m h).len (S.L y) = dist (S.Q i x) (S.Q i y) := by
  rw [Sphere.len,at_center,dist_comm,dist_eq_norm]
  rfl

end
end Voronoi.Watch
