import Voronoi.Barriers.Orientation

/-!
# Testing an arbitrary point of a winning line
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

def score (S : Sample R3 χ) (i : Finset S.label) (x : S.label) (W : R3) :=
  inner ℝ (normal S i x) ((S.L x).residual W)

def On (S : Sample R3 χ) (z : S.label) (W : R3) := (S.L z).foot W = W

theorem on_shift (S : Sample R3 χ) (i : Finset S.label) (z : S.label) (t : ℝ) :
    On S z (S.Q i z + t • (S.L z).u) := by
  have e : S.Q i z + t • (S.L z).u =
      (S.L z).atStation ((S.L z).station (S.X i)+t) := by
    simp only [Sample.Q,Site.foot,Site.atStation,add_smul,add_assoc]
  rw [On,e,Site.foot,Site.station_at]

theorem test (e : S.Hit i x z) (p : On S z W) :
    2*S.r i*score S i x W = ‖W-S.Q i x‖^2-‖W-S.Q i z‖^2 := by
  have h := Aspect.loss e.mem e.left e.right W
  rw [show (S.L z).foot W = W from p] at h
  rw [score,residual_dot S i x i]
  exact h

theorem upper (e : S.Hit i x z) (p : On S z W) :
    2*S.r i*score S i x W ≤ 2*‖W-S.Q i x‖*length S i x z - length S i x z ^ 2 := by
  have d : ‖W-S.Q i z‖^2 = ‖W-S.Q i x‖^2 -
      2*inner ℝ (W-S.Q i x) (S.Q i z-S.Q i x) + ‖S.Q i z-S.Q i x‖^2 := by
    rw [← norm_sub_sq_real,sub_sub_sub_cancel_right]
  rw [test e p,d]
  unfold ShortPairs.length
  linarith only [real_inner_le_norm (W-S.Q i x) (S.Q i z-S.Q i x)]

theorem lower (e : S.Hit i x z) (p : On S z W)
    (l : 10*‖W-S.Q i z‖ ≤ length S i x z) :
    length S i x z^2 ≤ 4*S.r i*score S i x W := by
  have r : 9/10*length S i x z ≤ ‖W-S.Q i x‖ := by
    unfold ShortPairs.length at *
    linarith only [l,norm_sub_rev (S.Q i z) W,
      norm_sub_le_norm_sub_add_norm_sub (S.Q i z) W (S.Q i x)]
  have g : ‖W-S.Q i z‖ ≤ length S i x z/10 := by linarith only [l]
  have h := length_pos e
  linarith only [test e p,pow_le_pow_left₀ (by positivity) r 2,
    pow_le_pow_left₀ (norm_nonneg _) g 2,sq_nonneg (length S i x z)]

theorem remote (e : S.Hit j x z) (p : On S z W)
    (d : ‖W-S.Q j x‖ ≤ 2*L+length S j x z/4) :
    S.r j*score S j x W ≤ 4*L^2 := by
  linarith only [upper e p,mul_le_mul_of_nonneg_right d (length_pos e).le,
    sq_nonneg (4*L-length S j x z)]

theorem losing (e : S.Hit i x z) (p : On S z W)
    (l : 10*‖W-S.Q i z‖ ≤ length S i x z)
    (h : 16*S.r i*score S j x W ≤ length S i x z^2) :
    Loss S i j x W := by
  have g := lower e p l
  have d := sq_pos_of_pos (length_pos e)
  constructor
  · exact pos_of_mul_pos_right (d.trans_le g) (by have := S.positive_r _ e.mem; positivity)
  change 2*score S j x W ≤ score S i x W
  apply le_of_mul_le_mul_left _ (S.positive_r _ e.mem)
  linarith only [g,h,d]

end
end Voronoi.Barriers
