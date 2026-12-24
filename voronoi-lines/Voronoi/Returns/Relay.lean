import Voronoi.Returns.Growth
import Voronoi.Stations.Move

/-!
# Using an intermediate observation on the second pair
-/

namespace Voronoi.Returns

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset S.label} {a t h w g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}

open Stations
variable {b : Frame R3} {e : Bool}

/-- The turn on the second edge dominates the part of the change to
which the first observation cannot apply its own one-sided test. -/
theorem relay (mi : i ∈ S.M) (mj : j ∈ S.M) (mx : x ∈ j)
    (f : Predicts S b t i x e)
    (near : 10*‖S.Q j x-S.Q i x‖ ≤ S.d i)
    (u : Turn S j k x (Angular.axes b e) E)
    (pos : 0 < t i) (gap : 1000000000000000000*t i ≤ E) :
    Move S (Angular.axes b e) (t i) i x k x := by
  let B₀ := Angular.axes b e
  have n := norm_sub_le_norm_sub_add_norm_sub (normal S i x) (normal S j x) (normal S k x)
  have r := S.positive_r _ mi
  have s := S.positive_r _ mj
  by_cases z : Large (S.r i) (S.r j) (t i) ‖normal S i x-normal S j x‖
  · have v := f j mj mx near z
    have d := u.strict s (by linarith only [pos,gap])
    have g := mul_le_mul_of_nonneg_left d.le r.le
    refine ⟨?_,?_⟩
    · linarith only [v.angle,u.angle,n,norm_nonneg (normal S i x-normal S k x)]
    linarith only [v.angle,v.amount,mul_le_mul_of_nonneg_left v.angle r.le,g,pos]
  have small := lt_of_not_ge (fun q => z (Or.inl q))
  have short : S.r j*‖normal S i x-normal S j x‖ ≤ 1000000000000000*t i := by
    rcases (not_and_or.mp (show ¬(1000000000*t i ≤ S.r i*‖normal S i x-normal S j x‖ ∧
        1000000000*t i ≤ S.r j*‖normal S i x-normal S j x‖) from
        fun h => z (Or.inr h))) with l|l
    · linarith only [l,mul_le_mul_of_nonneg_right small.le (norm_nonneg (normal S i x-normal S j x))]
    linarith only [l,pos]
  have w : 20*‖normal S i x-normal S j x‖ ≤ ‖normal S j x-normal S k x‖ := by
    apply le_of_mul_le_mul_left _ s
    linarith only [short,gap,u.amount]
  have high := val_le (S:=S) B₀ j i x x
  rw [norm_sub_rev] at high
  have l : ‖normal S j x-normal S k x‖ ≤ 2*(value S B₀ i x-value S B₀ k x) := by
    unfold B₀ at *
    linarith only [u.angle,w,high,norm_nonneg (normal S j x-normal S k x)]
  have m := mul_le_mul_of_nonneg_left l s.le
  have y := mul_le_mul_of_nonneg_right small.le
    (by linarith only [l,norm_nonneg (normal S j x-normal S k x)] :
      0 ≤ value S B₀ i x-value S B₀ k x)
  unfold B₀ at *
  refine ⟨?_,?_⟩
  · linarith only [n,w,u.angle,high,norm_nonneg (normal S j x-normal S k x)]
  linarith only [gap,u.amount,m,y,pos]

theorem relay_long (p : Measurements S a t) (mi : i ∈ S.M)
    (v : S.Hit j x y) (w : S.Hit k x y) (f : Predicts S b t i x e)
    (g : Predicts S b t j x e) (near : 10*‖S.Q j x-S.Q i x‖ ≤ S.d i)
    (pin : 10*‖S.Q k x-S.Q j x‖ ≤ S.d j)
    (far : 10000000000000000*S.d j ≤ ‖S.Q k y-S.Q k x‖)
    (gap : 1000000000000000000*t i ≤ t j) :
    Move S (Angular.axes b e) (t i) i x k x := by
  have l := long p v w (by linarith only [pin,norm_nonneg (S.Q k x-S.Q j x)]) far
  exact relay mi v.mem v.left f near (g _ w.mem w.left pin l) (p.pt _ mi) gap

end
end Voronoi.Returns
