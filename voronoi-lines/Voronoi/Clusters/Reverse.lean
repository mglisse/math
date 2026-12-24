import Voronoi.Clusters.Constants

/-!
# Relating the two transverse widths of a short chord
-/

namespace Voronoi.Clusters

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
open ShortPairs TwoScales
variable {D₀ : S.label → Prop} {w : Finset S.label → ℝ} {Y₀ : Finset S.label → R3}

theorem reverse_side (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) :
    ‖side S i y x‖ ≤ ‖side S i x y‖ + ‖(S.L y).u-(S.L x).u‖*ShortPairs.length S i x y := by
  have v := Bundle.projection (S.L y).unit (S.L x).unit (S.Q i y-S.Q i x)
  have f : ‖Height.h (S.L y).u (S.Q i y-S.Q i x)‖ = ‖side S i y x‖ := by
    rw [← neg_sub (S.Q i x) (S.Q i y),map_neg,norm_neg]
    change ‖Height.h (S.L y).u (S.Q i x-(S.L y).foot (S.X i))‖ = _
    rw [Bundle.residual]
    rfl
  have g : ‖Height.h (S.L x).u (S.Q i y-S.Q i x)‖ = ‖side S i x y‖ := by
    change ‖Height.h (S.L x).u (S.Q i y-(S.L x).foot (S.X i))‖ = _
    rw [Bundle.residual]
    rfl
  rw [f,g] at v
  exact v

theorem reverse (p : Measurements S a t) (e : S.Hit i x y) :
    ‖side S i y x‖ ≤ ‖side S i x y‖ + (6*a i)*ShortPairs.length S i x y := by
  obtain ⟨N,hn,z⟩ := p.direction e.mem
  have d : ‖((S.L y).face N).u-((S.L x).face N).u‖ ≤ 6*a i := by
    have l := norm_sub_le_norm_sub_add_norm_sub ((S.L y).face N).u N ((S.L x).face N).u
    rw [norm_sub_rev N,Bundle.face_gap _ hn,Bundle.face_gap _ hn] at l
    linarith only [l,z x e.left,z y e.right]
  have v := reverse_side (Bundle.orient S N) i x y
  rw [side_face,side_face,len_face] at v
  exact v.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right d (length_pos e).le))

def Large (S : Sample R3 χ) (K : ℝ) (i : Finset S.label) :=
  ∀ x ∈ i, ∀ y ∈ i, x ≠ y → S.d i ≤ K*ShortPairs.length S i x y ∨
    Visits.width S i i ≤ K*max ‖side S i x y‖ ‖side S i y x‖

theorem both (p : Measurements S a t) (e : S.Hit i x y)
    (w : a i*S.d i = Visits.width S i i) (h : Large S K i) (pk : 1 ≤ K)
    (s : 12*K*ShortPairs.length S i x y ≤ S.d i) :
    a i*S.d i ≤ (2*K)*‖side S i x y‖ := by
  have b := h x e.left y e.right e.ne
  rcases b with b|b
  · linarith only [s,b,S.positive_d i e.mem]
  rw [← w] at b
  have v : max ‖side S i x y‖ ‖side S i y x‖ ≤
      ‖side S i x y‖ + (6*a i)*ShortPairs.length S i x y :=
    max_le (le_add_of_nonneg_right (mul_nonneg (by have := p.pa _ e.mem; positivity)
      (length_pos e).le)) (reverse p e)
  linarith only [b,mul_le_mul_of_nonneg_left v (zero_le_one.trans pk),
    mul_le_mul_of_nonneg_left s (p.pa i e.mem).le]

end
end Voronoi.Clusters
