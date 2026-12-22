import Voronoi.Stations.Station

/-!
# Propagation of an angular margin along one edge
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

/-- The measured angle at the first contact. -/
def value (S : Sample R3 χ) (b : Frame R3) (i : Finset S.label) (x : S.label) :=
  inner ℝ (normal S i x) b.e

structure Advance (S : Sample R3 χ) (b : Frame R3) (i : Finset S.label)
    (x y : S.label) (j : Finset S.label) : Prop where
  turn : ‖normal S i x-normal S j x‖ ≤ 2*(value S b i x-value S b j x)
  margin : 1000000*|pos S i y| ≤ S.r i*(value S b i x-value S b j x)

namespace Advance

theorem strict (a : Advance S b i x y j) (p : Far S s i x y) :
    value S b j x < value S b i x :=
  sub_pos.mp (pos_of_mul_pos_right ((mul_pos (by norm_num) p.away).trans_le a.margin)
    (S.positive_r _ p.hit.mem).le)

/-- Before moving to the next observation, the longitudinal component is
small relative to the margin. -/
theorem first (a : Advance S b i x y j) (p : Far S s i x y) :
    500000*|inner ℝ (S.L y).u (normal S i x)| ≤ value S b i x-value S b j x := by
  apply le_of_mul_le_mul_left _ (S.positive_r _ p.hit.mem)
  linarith only [a.margin,p.magnitude.2]

theorem transfer (a : Advance S b i x y j)
    (d : ‖(S.L z).u-(S.L x).u‖ ≤ 1/10000000) :
    1000000*|inner ℝ (S.L z).u (normal S i x)-inner ℝ (S.L z).u (normal S j x)| ≤
      value S b i x-value S b j x := by
  have u := (abs_real_inner_le_norm ((S.L z).u-(S.L x).u) (normal S i x-normal S j x)).trans
    (mul_le_mul_of_nonneg_right d (norm_nonneg _))
  rw [inner_sub_left,inner_sub_right,inner_sub_right,normal_orth,normal_orth,
    sub_zero,sub_zero] at u
  linarith only [u,a.turn,norm_nonneg (normal S i x-normal S j x)]

private theorem combine (e : 1000000*|α-β| ≤ A) (f : 500000*|α| ≤ A) :
    250000*|β| ≤ A := by
  have t := abs_sub α (α-β)
  rw [sub_sub_cancel] at t
  linarith only [e,f,t,abs_nonneg (α-β)]

theorem last (a : Advance S b i x y j) (g : Caps S b) (p : Far S s i x y) :
    250000*|inner ℝ (S.L y).u (normal S j x)| ≤ value S b i x-value S b j x := by
  exact combine (a.transfer (g.apart p.hit.mem p.hit.right p.hit.left)) (a.first p)

/-- At the anchor we can use the second line from another edge with
the same first label. The intermediate observation belongs to that edge. -/
theorem anchor (a : Advance S b i x y j) (g : Caps S b)
    (p : Far S s i x y) (q : Far S s j x z) (u : Advance S b j x z k) :
    250000*|inner ℝ (S.L z).u (normal S i x)| ≤ value S b i x-value S b k x := by
  have e := a.transfer (g.apart q.hit.mem q.hit.right q.hit.left)
  rw [abs_sub_comm] at e
  exact combine (e.trans (sub_le_sub_left (u.strict q).le _))
    ((u.first q).trans (sub_le_sub_right (a.strict p).le _))

end Advance

end
end Voronoi.Stations
