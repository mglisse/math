import Voronoi.Stations.Advance

/-!
# The upper and lower observations at one station interval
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

theorem val_le (b : Frame R3) (i j : Finset S.label) (x y : S.label) :
    value S b i x-value S b j y ≤ ‖normal S i x-normal S j y‖ := by
  unfold value
  rw [← inner_sub_left]
  exact (le_abs_self _).trans (Local.axis_bound b.norme _)

/-- The same estimate works when the two normals are at different
first labels. The common second direction replaces their two axes. -/
theorem along_second (g : Caps S b) (p : S.Hit i x y) (m : j ∈ S.M) (mx : x' ∈ j)
    (l : 250000*|inner ℝ (S.L y).u (normal S i x)| ≤ ‖normal S i x-normal S j x'‖)
    (h : 250000*|inner ℝ (S.L y).u (normal S j x')| ≤ ‖normal S i x-normal S j x'‖) :
    Along b (normal S i x-normal S j x') := by
  refine along (norm_normal p.mem p.left) (norm_normal m mx)
    (g.near _ p.mem _ p.left) (g.near _ m _ mx) (g.direction _ p.mem _ p.right) ?_
  rw [inner_sub_right]
  refine (mul_le_mul_of_nonneg_left (abs_sub ..) (by norm_num : (0:ℝ) ≤ 1000)).trans ?_
  linarith only [l,h,norm_nonneg (normal S i x-normal S j x')]

structure Relative (S : Sample R3 χ) (b : Frame R3) (i : Finset S.label)
    (x y : S.label) (N : R3) : Prop where
  direction : Along b (normal S i x-N)
  narrow : 10000*|pos S i y| ≤ S.r i*‖normal S i x-N‖

theorem above (g : Caps S b) (p : Far S s i x y) (m : j ∈ S.M) (mx : x ∈ j)
    (a : Advance S b i x y j) :
    Relative S b i x y (normal S j x) ∧ 0 < inner ℝ (normal S i x-normal S j x) b.e := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · refine along (norm_normal p.hit.mem p.hit.left) (norm_normal m mx)
      (g.near _ p.hit.mem _ p.hit.left) (g.near _ m _ mx)
      (g.direction _ p.hit.mem _ p.hit.left) ?_
    rw [inner_sub_right,normal_orth,normal_orth,sub_zero,abs_zero,mul_zero]
    exact norm_nonneg _
  · linarith only [a.margin,p.away,mul_le_mul_of_nonneg_left
      (val_le b (S:=S) i j x x) (S.positive_r _ p.hit.mem).le]
  rw [inner_sub_left]
  exact sub_pos.mpr (a.strict p)

/-- The anchor is at first label `x`. An observation at `x'` preceded
by one already below the anchor has small longitudinal components. -/
theorem below (g : Caps S b) (p : Far S s i x' y) (m : j ∈ S.M) (mx : x ∈ j)
    (w : Far S s k x' y) (l : Advance S b k x' y i)
    (h : value S b k x' < value S b j x)
    (u : 250000*|inner ℝ (S.L y).u (normal S j x)| ≤ value S b j x-value S b k x') :
    Relative S b i x' y (normal S j x) ∧ inner ℝ (normal S i x'-normal S j x) b.e < 0 := by
  have t := val_le b (S:=S) j i x x'
  rw [norm_sub_rev] at t
  have d := l.strict w
  have v := (l.last g w).trans ((sub_le_sub_right h.le _).trans t)
  have a := u.trans ((sub_le_sub_left d.le _).trans t)
  refine ⟨⟨along_second g p.hit m mx v a,?_⟩,?_⟩
  · linarith only [p.magnitude.1,mul_le_mul_of_nonneg_left v (S.positive_r _ p.hit.mem).le,
      p.away]
  rw [inner_sub_left]
  exact sub_neg.mpr (d.trans h)

end
end Voronoi.Stations
