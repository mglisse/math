import Voronoi.Interior.Band
import Voronoi.Strides.Change

/-!
# Preserving a separate position error at each end of a comparison
-/

namespace Voronoi.Interior

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ContactOrder hiding value angle
open Stations
variable {b : Frame R3} {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open ShortPairs Soft

open Strides

/-- Track the whole last turn, even when the last radius is arbitrarily
small compared with the intermediate one. -/
theorem join (q : Strides.Range S i j x D R)
    (test : Predicts S b t i x e)
    (u : Turn S j k x (Angular.axes b e) (t j))
    (p : 0 < t i) (gap : 10^20*t i*D^2 ≤ t j*S.d i^2) :
    Joined S (Angular.axes b e) t i j k x ∧
    ‖normal S j x-normal S k x‖ ≤ 2*(value S (Angular.axes b e) i x-value S (Angular.axes b e) k x) := by
  refine ⟨Strides.join q test u p gap,?_⟩
  have g := discount q gap
  have h := q.positive
  have s := S.positive_r _ q.later
  have a : 0 < t j := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) g) h.le
  by_cases z : Large (S.r i) R (t i) ‖normal S i x-normal S j x‖
  · have v := test q z
    linarith only [v.angle,u.angle,norm_nonneg (normal S i x-normal S j x),
      norm_nonneg (normal S j x-normal S k x)]
  have l := (fails p s h z g (norm_nonneg _)).1
  have w : 100*‖normal S i x-normal S j x‖ ≤ ‖normal S j x-normal S k x‖ := by
    apply le_of_mul_le_mul_left _ s
    linarith only [l,u.amount,a]
  have high := val_le (S:=S) (Angular.axes b e) j i x x
  rw [norm_sub_rev] at high
  linarith only [w,u.angle,high,norm_nonneg (normal S i x-normal S j x)]

structure Margin (S : Sample R3 χ) (b : Frame R3) (i k : Finset S.label)
    (x z : S.label) (A B : ℝ) : Prop where
  turn : ‖normal S i x-normal S k z‖ ≤ 2*(value S b i x-value S b k z)
  first : A ≤ 2*S.r i*(value S b i x-value S b k z)
  last : B ≤ 2*S.r k*(value S b i x-value S b k z)

theorem change (mi : i ∈ S.M) (mk : k ∈ S.M)
    (high : 9*‖normal S i y-normal S k y‖ ≤ 10*(value S b i y-value S b k y))
    (early : A ≤ S.r i*(value S b i y-value S b k y))
    (late : B ≤ S.r k*(value S b i y-value S b k y))
    (one : 100*‖S.Q i y-S.Q i x‖ ≤ A)
    (two : 100*‖S.Q k y-S.Q k z‖ ≤ B) :
    Margin S b i k x z A B := by
  have r := S.positive_r _ mi
  have u := S.positive_r _ mk
  let v := value S b i y-value S b k y
  have w : 100*‖normal S i y-normal S i x‖ ≤ v := by
    have d := same_station mi y x
    rw [norm_sub_rev (S.Q i x)] at d
    apply le_of_mul_le_mul_left _ r
    unfold v
    linarith only [early,d,one]
  have l : 100*‖normal S k z-normal S k y‖ ≤ v := by
    apply le_of_mul_le_mul_left _ u
    unfold v
    linarith only [late,same_station mk z y,two]
  have a := val_le b (S:=S) i i y x
  have f := val_le b (S:=S) k k z y
  have n := norm_nonneg (normal S i y-normal S i x)
  have h : v ≤ 2*(value S b i x-value S b k z) := by
    unfold v at *
    linarith only [w,l,a,f,n]
  refine ⟨?_,?_,?_⟩
  · have t₀ := norm_sub_le_norm_sub_add_norm_sub (normal S i x) (normal S i y) (normal S k z)
    have t₁ := norm_sub_le_norm_sub_add_norm_sub (normal S i y) (normal S k y) (normal S k z)
    rw [norm_sub_rev (normal S i x) (normal S i y)] at t₀
    rw [norm_sub_rev (normal S k y) (normal S k z)] at t₁
    unfold v at *
    linarith only [high,w,l,a,f,n,t₀,t₁]
  · unfold v at h
    linarith only [early,mul_le_mul_of_nonneg_left h r.le]
  unfold v at h
  linarith only [late,mul_le_mul_of_nonneg_left h u.le]

end
end Voronoi.Interior
