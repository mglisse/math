import Voronoi.Soft.Pin

/-!
# Passing between normals and directions from the common spatial point
-/

namespace Voronoi.Soft

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
open ShortPairs
variable {w : Finset S.label → ℝ}

theorem tiny (p : Chords.Mixed S c i x y) : 10*‖S.Q i x‖ ≤ S.d i := by
  linarith only [p.tiny,mul_le_mul_of_nonneg_right p.cap p.pd.le]

theorem center (p : Chords.Mixed S c i x y) : ‖S.X i‖ ≤ 2*S.r i := by
  obtain ⟨z,m,d⟩ := Travel.distant p.hit.mem x
  have a : ‖S.X i-S.Q i x‖ = S.r i := (S.s.mark _ p.hit.mem).radius _ p.hit.left
  have b : ‖S.X i-S.Q i z‖ = S.r i := (S.s.mark _ p.hit.mem).radius _ m
  have h := norm_sub_le_norm_sub_add_norm_sub (S.Q i z) (S.X i) (S.Q i x)
  rw [norm_sub_rev (S.Q i z) (S.X i)] at h
  linarith only [tiny p,d,h,a,b,norm_le_norm_sub_add (S.X i) (S.Q i x),S.positive_r _ p.hit.mem]

theorem close (p : Chords.Mixed S c i x y) :
    ‖view S i-normal S i x‖ ≤ 2*aperture S i := by
  have m := p.hit.mem
  have f := NearFoot.normalized (norm_normal m p.hit.left) p.length (S.positive_r _ m).le
  rw [residual m,sub_sub_cancel] at f
  apply le_of_mul_le_mul_left _ p.length
  rw [mul_left_comm,p.spread]
  unfold view
  linarith only [f,tiny p,p.pd]

theorem dot_change (p : Chords.Mixed S c i x y) (unit : ‖U‖ = 1) :
    |inner ℝ U (view S i)-inner ℝ U (normal S i x)| ≤ 2*aperture S i := by
  rw [← inner_sub_right]
  exact (abs_real_inner_le_norm _ _).trans (by rw [unit,one_mul]; exact close p)

theorem angle_change (p : Chords.Mixed S c i x y) (q : Chords.Mixed S c j x y) :
    angle S i j x ≤ 2*aperture S i + Chords.change S i j + 2*aperture S j := by
  unfold ShortPairs.angle Chords.change
  have h := norm_sub_le_norm_sub_add_norm_sub (normal S i x) (view S i) (normal S j x)
  rw [norm_sub_rev (normal S i x) (view S i)] at h
  linarith only [h,close p,close q,
    norm_sub_le_norm_sub_add_norm_sub (view S i) (view S j) (normal S j x)]

end
end Voronoi.Soft
