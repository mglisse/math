import Voronoi.Tables.Count
import Voronoi.Nesting.Linear

/-!
# Comparing contact normals by a test point on a third line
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

/-- A point on a competing line has a positive projection at one
mark. Its projection at the other mark loses at least half the value. -/
structure Loss (S : Sample R3 χ) (i j : Finset S.label) (x : S.label) (W : R3) : Prop where
  positive : 0 < inner ℝ (normal S i x) ((S.L x).residual W)
  half : 2*inner ℝ (normal S j x) ((S.L x).residual W) ≤
    inner ℝ (normal S i x) ((S.L x).residual W)

def turns (S : Sample R3 χ) (i j : Finset S.label) (x : S.label)
    (f : Frame R3) (o : Bool) :=
  0 < inner ℝ (normal S i x-normal S j x) (Angular.axes f o).e

theorem turns.asymm (h : turns S i j x f o) : ¬ turns S j i x f o := by
  intro l
  unfold turns at h l
  rw [inner_sub_left] at h l
  exact (sub_pos.mp h).asymm (sub_pos.mp l)

namespace Loss
variable (p : Loss S i j x W)
include p

theorem drop :
    inner ℝ (normal S i x) ((S.L x).residual W) ≤
      2*inner ℝ (normal S i x-normal S j x) ((S.L x).residual W) := by
  rw [inner_sub_left]
  linarith only [p.half]

theorem cost :
    inner ℝ (normal S i x) ((S.L x).residual W) ≤
      2*angle S i j x*‖(S.L x).residual W‖ := by
  rw [mul_assoc]
  exact p.drop.trans (mul_le_mul_of_nonneg_left (real_inner_le_norm ..) (by norm_num))

theorem orient (g : Caps S f) (mi : i ∈ S.M) (mx : x ∈ i) (mj : j ∈ S.M) (h : x ∈ j) :
    turns S i j x f (sense f ((S.L x).residual W)) := by
  have t := g.near _ mi _ mx
  have l : angle S i j x ≤ 1/1000000 := by
    unfold ShortPairs.angle
    linarith only [t,g.near _ mj _ h,norm_sub_rev f.T (normal S j x),
      norm_sub_le_norm_sub_add_norm_sub (normal S i x) f.T (normal S j x)]
  have alongW : Along f ((S.L x).residual W) := by
    have m := change (g.direction _ mi _ mx) ((S.L x).residual W)
    have n := change t ((S.L x).residual W)
    rw [real_inner_comm (S.L x).u,Site.residual_orth,abs_zero] at m
    rw [real_inner_comm (normal S i x),abs_of_pos p.positive] at n
    unfold Stations.Along
    linarith only [m,n,p.cost,mul_le_mul_of_nonneg_right l (norm_nonneg ((S.L x).residual W)),
      norm_nonneg ((S.L x).residual W)]
  have a : 0 < ‖(S.L x).residual W‖*‖normal S i x-normal S j x‖ := by
    have e := p.cost
    unfold ShortPairs.angle at e
    linarith only [e,p.positive]
  have z := predict (normal_along g mi mx mj h) alongW a (by
    linarith only [p.positive,p.drop,a])
  exact lt_of_not_ge (fun d => by
    linarith only [d,z,pos_of_mul_pos_right a (norm_nonneg _)])

end Loss

end
end Voronoi.Barriers
