import Voronoi.Plot.Levels

/-!
# Locating the first contact along a repeated short pair
-/

namespace Voronoi.Plot

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V : R3} {d r s c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
variable {p : Parameters χ} {o : ℤ}

namespace Model
variable (f : Model S p)

theorem projected (S : Sample R3 χ) (i j : Finset S.label) (x y : S.label)
    (u : Chords.slope S x y ≤ 1/2) :
    Chords.slope S x y * dist (S.Q j x) (S.Q i x) ≤
      2*(Soft.size S j x y + Soft.size S i x y) := by
  let G := Height.h (S.L y).u
  have n := norm_sub_le (G (S.Q j x-S.Q i y)) (G (S.Q i x-S.Q i y))
  rw [← map_sub,sub_sub_sub_cancel_right,Travel.travel S i j x,map_smul,norm_smul,
    Real.norm_eq_abs] at n
  have z := Powers.projected_gap (S.L y).unit (S.L x).unit
  rw [Soft.gap_eq u] at z
  rw [dist_eq_norm,Travel.length,mul_comm]
  apply (mul_le_mul_of_nonneg_left z (abs_nonneg _)).trans
  rw [mul_left_comm]
  unfold G at n
  rw [Stations.projected,Stations.projected] at n
  exact mul_le_mul_of_nonneg_left n (by norm_num)

theorem tiny_angle (m : i ∈ S.M) : f.sigma i ≤ 1/2 := by
  have z : f.sigma i ≤ p.c :=
    f.group.dir _ m _ (f.chord m).hit.right _ m _ (f.chord m).hit.left
  linarith only [z,p.units.narrow]

theorem same_pair (e : f.R.short i = f.R.short j) :
    f.R.x i = f.R.x j ∧ f.R.y i = f.R.y j := Prod.mk.inj e

theorem motion (mi : i ∈ S.M) (mj : j ∈ S.M) (e : f.R.short i = f.R.short j) :
    f.sigma i * dist (f.pos j) (f.pos i) ≤ 2*(f.width j+f.width i) := by
  have h := projected S i j (f.R.x i) (f.R.y i) (f.tiny_angle mi)
  have z := f.same_pair e
  have v := (f.chord mj).first
  rw [←z.1,←z.2] at v
  rw [v,(f.chord mi).first] at h
  unfold pos width sigma
  rw [←z.1,←z.2]
  exact h

theorem limited (m : i ∈ S.M) (e : f.H i ≤ f.t i) :
    10^40*f.width i < f.sigma i*S.d i := by
  rcases (f.chord m).width with h|h
  · have l := mul_le_mul_of_nonneg_left e (f.ps m).le
    rw [mul_comm (f.sigma i),f.identity m] at l
    apply lt_of_lt_of_le h
    change f.a i*f.len i ≤ f.sigma i*S.d i
    rw [f.group.size _ m,←mul_assoc,mul_comm _ (f.a i)]
    exact mul_le_mul_of_nonneg_left l (f.pa m).le
  exact h

theorem fixed (mi : i ∈ S.M) (mj : j ∈ S.M) (e : f.R.short i = f.R.short j)
    (u : f.width j ≤ f.width i) (a : f.H i ≤ f.t i) :
    10^39*dist (f.pos j) (f.pos i) ≤ S.d i := by
  apply le_of_mul_le_mul_left _ (f.ps mi)
  have v := f.limited mi a
  linarith only [f.motion mi mj e,v,u,mul_pos (f.ps mi) (S.positive_d _ mi)]

end Model

end
end Voronoi.Plot
