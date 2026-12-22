import Voronoi.Stations.Frame

/-!
# Short segments on the lines of a mark
-/

namespace Voronoi.Stations

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}

/-- A point at distance at most one thousandth of the diameter from
a contact, on the same line. -/
def Obstacle (S : Sample R3 χ) (k : Finset S.label) (W : R3) :=
  ∃ y ∈ k, ∃ T : ℝ, 1000*|T| ≤ S.d k ∧ W = S.Q k y+T • (S.L y).u

theorem at_contact (m : k ∈ S.M) (mx : x ∈ k) : Obstacle S k (S.Q k x) :=
  ⟨x,mx,0,by simpa using (S.positive_d _ m).le,by simp⟩

theorem projected (S : Sample R3 χ) (i : Finset S.label) (x : S.label) (W : R3) :
    Height.h (S.L x).u (W-S.Q i x) = (S.L x).residual W :=
  Bundle.residual (S.L x) (S.X i) W

theorem residual_dot (S : Sample R3 χ) (i : Finset S.label) (x : S.label)
    (j : Finset S.label) (W : R3) :
    inner ℝ (normal S i x) ((S.L x).residual W) = inner ℝ (normal S i x) (W-S.Q j x) := by
  rw [← projected S j,Height.horizontal,inner_sub_right,real_inner_smul_right,
    real_inner_comm (S.L x).u,normal_orth,mul_zero,sub_zero]

namespace Obstacle

theorem avoid (o : Obstacle S k W) (m : i ∈ S.M) (mx : x ∈ i) :
    2*S.r i*inner ℝ (normal S i x) (W-S.Q i x) ≤ ‖W-S.Q i x‖^2 := by
  obtain ⟨y,_,T,_,rfl⟩ := o
  rw [add_sub_right_comm]
  exact Aspect.test_shift m mx y k T

theorem near (o : Obstacle S k W) (m : k ∈ S.M) (mx : x ∈ k) :
    1000*‖W-S.Q k x‖ ≤ 1001*S.d k := by
  obtain ⟨y,l,T,a,rfl⟩ := o
  rw [add_sub_right_comm]
  have t := norm_add_le (S.Q k y-S.Q k x) (T • (S.L y).u)
  rw [norm_smul,Real.norm_eq_abs,(S.L y).unit,mul_one] at t
  linarith only [t,Aspect.span m mx l,a]

theorem lower (o : Obstacle S k W) (m : k ∈ S.M) (mx : x ∈ k) :
    -(S.d k^2) ≤ 2000000*S.r k*inner ℝ (normal S k x) (W-S.Q k x) := by
  obtain ⟨y,l,T,a,rfl⟩ := o
  let W := S.Q k y+T • (S.L y).u
  have eq : (S.L y).foot W = W := by
    have e : W = (S.L y).atStation ((S.L y).station (S.X k)+T) := by
      simp only [W,Sample.Q,Site.foot,Site.atStation,add_smul,add_assoc]
    rw [e,Site.foot,Site.station_at]
  have t := Aspect.loss m mx l W
  rw [eq,show W-S.Q k y = T • (S.L y).u from add_sub_cancel_left ..,
    norm_smul,Real.norm_eq_abs,(S.L y).unit,mul_one] at t
  change -(S.d k^2) ≤ 2000000*S.r k*inner ℝ (normal S k x) (W-S.Q k x)
  linarith only [t,pow_le_pow_left₀ (by positivity) a 2,sq_nonneg ‖W-S.Q k x‖]

theorem narrow (o : Obstacle S k W) (g : Group S c J a t) (m : k ∈ S.M) (mx : x ∈ k) :
    ‖(S.L x).residual W‖ ≤ 2*(a k*S.d k) := by
  obtain ⟨y,l,T,u,rfl⟩ := o
  rw [← projected S k,add_sub_right_comm,map_add,map_smul]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  have h := (Bundle.horizontal_direction (S.L x).unit (S.L y).u).trans (g.near _ m _ l _ mx)
  linarith only [g.toMeasurements.across m mx l,
    mul_le_mul_of_nonneg_left h (abs_nonneg T),mul_le_mul_of_nonneg_left u (g.pa _ m).le,
    mul_pos (g.pa _ m) (S.positive_d _ m)]

end Obstacle

end
end Voronoi.Stations
