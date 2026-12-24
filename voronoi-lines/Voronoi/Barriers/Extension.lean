import Voronoi.Barriers.Sides

/-!
# A test point farther along the third line
-/

namespace Voronoi.Barriers

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs
variable {b : Finset S.label → ℕ}
open Stations Midpoints
variable {f : Frame R3} {o : Bool} {P₀ : R3} {a₁ b₁ δ₁ : ℝ}

/-- Move a distance twice the displacement of the contact on the common line. -/
structure Aim (S : Sample R3 χ) (i : Finset S.label) (x z : S.label) (s : ℝ) (W : R3) :
    Prop where
  shift : ∃ T : ℝ, |T| = 2*s ∧ W = S.Q i z + T • (S.L z).u
  high : length S i x z * (length S i x z+s) ≤ 2*S.r i*score S i x W

theorem aim (p : Stretch.Visit S a t i x z) (u : 0 ≤ s) :
    ∃ W, Aim S i x z s W := by
  let c := inner ℝ (normal S i x) (S.L z).u
  obtain ⟨T,w,g⟩ : ∃ T : ℝ, |T| = 2*s ∧ T*c = 2*s*|c| := by
    rcases le_total 0 c with l|l
    · exact ⟨2*s,abs_of_nonneg (by positivity),by rw [abs_of_nonneg l]⟩
    exact ⟨-(2*s),by rw [abs_neg,abs_of_nonneg (by positivity : 0 ≤ 2*s)],
      by rw [abs_of_nonpos l]; ring⟩
  refine ⟨_,⟨T,w,rfl⟩,?_⟩
  have b : length S i x z ≤ 2*S.r i*|c| := by
    have q := (slope_size p.hit.mem x z).2
    rw [ShortPairs.slope,real_inner_comm (normal S i x)] at q
    unfold c
    linarith only [q,p.narrow,length_pos p.hit]
  have e := Breadth.chord p.hit.mem p.hit.left p.hit.right
  rw [← ShortPairs.length] at e
  rw [score,residual_dot S i x i,add_sub_right_comm,inner_add_right,real_inner_smul_right,
    show inner ℝ (normal S i x) (S.L z).u = c from rfl,g]
  linarith only [e,mul_le_mul_of_nonneg_right b u,mul_nonneg (length_pos p.hit).le u]

namespace Aim
variable (p : Aim S i x z s W)
include p

theorem on : On S z W := by
  obtain ⟨d,_,rfl⟩ := p.shift
  exact on_shift ..

theorem span : ‖W-S.Q i z‖ = 2*s := by
  obtain ⟨d,h,rfl⟩ := p.shift
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,(S.L z).unit,mul_one,h]

theorem width (r : Stretch.Visit S a t i x z) :
    ‖(S.L x).residual W‖ ≤ 16*a i*(length S i x z+s) := by
  obtain ⟨d,u,rfl⟩ := p.shift
  rw [← Stations.projected S i,add_sub_right_comm,map_add,map_smul]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,Real.norm_eq_abs,Stations.projected]
  have h : ‖(S.L x).residual (S.Q i z)‖ ≤ a i*S.d i :=
    (show ‖side S i x z‖ ≤ Powers.width S i x z from le_max_left ..).trans r.upper
  have v := (Bundle.horizontal_direction (S.L x).unit (S.L z).u).trans r.tilt
  rw [u]
  have ps : 0 ≤ 2*s := by rw [← u]; exact abs_nonneg d
  linarith only [h,mul_le_mul_of_nonneg_left v ps,
    mul_le_mul_of_nonneg_left r.long r.pa.le,mul_pos r.pa (length_pos r.hit)]

theorem avoid (mi : k ∈ S.M) (mx : x ∈ k) (v : ‖S.Q k x-S.Q i x‖ ≤ s) :
    2*S.r k*score S k x W ≤ (length S i x z+3*s)^2 := by
  have d : ‖W-S.Q k x‖ ≤ length S i x z+3*s := by
    unfold ShortPairs.length
    linarith only [p.span,norm_sub_rev (S.Q k x) (S.Q i x),v,
      norm_sub_le_norm_sub_add_norm_sub W (S.Q i z) (S.Q i x),
      norm_sub_le_norm_sub_add_norm_sub W (S.Q i x) (S.Q k x)]
  refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) d 2)
  obtain ⟨d,_,rfl⟩ := p.shift
  rw [score,residual_dot S k x k,add_sub_right_comm]
  exact Aspect.test_shift mi mx _ _ _

end Aim

end
end Voronoi.Barriers
