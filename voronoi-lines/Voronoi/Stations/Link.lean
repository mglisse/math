import Voronoi.Stations.Probe

/-!
# Transferring the obstacle estimates to a nearby contact
-/

namespace Voronoi.Stations

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}

/-- Contact `x` at `i` is near contact `z` of the assigned root `k`. -/
structure Link (S : Sample R3 χ) (i k : Finset S.label) (x z : S.label) : Prop where
  mem : i ∈ S.M
  root : k ∈ S.M
  here : x ∈ i
  there : z ∈ k
  low : S.r k ≤ 2*S.r i
  high : S.r i ≤ 2*S.r k
  close : 100000000*‖S.Q k z-S.Q i x‖ ≤ S.d k
  tilt : 100000000*S.r k*‖normal S k z-normal S i x‖ ≤ S.d k

theorem self_link (m : k ∈ S.M) (mx : x ∈ k) : Link S k k x x := by
  have r := S.positive_r _ m
  have d := S.positive_d _ m
  exact ⟨m,m,mx,mx,by linarith,by linarith,by simpa using d.le,by simpa using d.le⟩

namespace Link
variable (p : Link S i k x z)
include p

theorem reach (o : Obstacle S k W) : ‖W-S.Q i x‖ ≤ 2*S.d k := by
  linarith only [norm_sub_le_norm_sub_add_norm_sub W (S.Q k z) (S.Q i x),
    o.near p.root p.there,p.close,S.positive_d _ p.root]

theorem upper (o : Obstacle S k W) : S.r i*inner ℝ (normal S i x) ((S.L x).residual W) ≤
    2*S.d k^2 := by
  rw [residual_dot S i x i W]
  linarith only [o.avoid p.mem p.here,pow_le_pow_left₀ (norm_nonneg _) (p.reach o) 2]

theorem later (o : Obstacle S k W) (m : j ∈ S.M) (mx : x ∈ j)
    (close : 10*‖S.Q j x-S.Q i x‖ ≤ S.d k) :
    S.r j*inner ℝ (normal S j x) ((S.L x).residual W) ≤ 3*S.d k^2 := by
  have l : 10*‖W-S.Q j x‖ ≤ 21*S.d k := by
    linarith only [norm_sub_le_norm_sub_add_norm_sub W (S.Q i x) (S.Q j x),
      norm_sub_rev (S.Q i x) (S.Q j x),p.reach o,close]
  rw [residual_dot S j x j W]
  linarith only [o.avoid m mx,pow_le_pow_left₀ (by positivity) l 2,sq_nonneg (S.d k)]

theorem transfer (o : Obstacle S k W) :
    S.r k*inner ℝ (normal S k z) (W-S.Q k z) ≤
      S.r k*inner ℝ (normal S i x) ((S.L x).residual W) + S.d k^2/10000000 := by
  have r := S.positive_r _ p.root
  have h := (real_inner_le_norm (normal S k z-normal S i x) (W-S.Q i x)).trans
    (mul_le_mul_of_nonneg_left (p.reach o) (norm_nonneg _))
  rw [inner_sub_left] at h
  have a := support p.root p.there i x
  rw [norm_sub_rev (S.Q i x)] at a
  rw [residual_dot S i x i W,show W-S.Q k z = W-S.Q i x+(S.Q i x-S.Q k z) by abel,
    inner_add_right]
  linarith only [a,mul_le_mul_of_nonneg_left h r.le,
    mul_le_mul_of_nonneg_right p.tilt (S.positive_d _ p.root).le,
    pow_le_pow_left₀ (by positivity) p.close 2,sq_nonneg (S.d k)]

theorem lower (o : Obstacle S k W) :
    -(S.d k^2) ≤ 100000*S.r i*inner ℝ (normal S i x) ((S.L x).residual W) := by
  rcases le_total 0 (inner ℝ (normal S i x) ((S.L x).residual W)) with h|h
  · exact (neg_nonpos.mpr (sq_nonneg _)).trans (mul_nonneg
      (mul_pos (by norm_num) (S.positive_r _ p.mem)).le h)
  linarith only [o.lower p.root p.there,p.transfer o,mul_le_mul_of_nonpos_right p.high h,
    sq_nonneg (S.d k)]

theorem arm (l : y ∈ k) (strong : S.d k ≤ 2*‖S.Q k y-S.Q k z‖) :
    S.d k^2 ≤ 20*S.r i*inner ℝ (normal S i x) ((S.L x).residual (S.Q k y)) := by
  have a : S.d k^2 ≤ 10*S.r k*inner ℝ (normal S i x) ((S.L x).residual (S.Q k y)) := by
    linarith only [p.transfer (at_contact p.root l),Breadth.chord p.root p.there l,
      pow_le_pow_left₀ (S.positive_d _ p.root).le strong 2,sq_nonneg (S.d k)]
  have t := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans a)
    (mul_pos (by norm_num) (S.positive_r _ p.root))
  linarith only [a,mul_le_mul_of_nonneg_right p.low t]

end Link

end
end Voronoi.Stations
