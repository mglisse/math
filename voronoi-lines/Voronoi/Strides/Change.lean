import Voronoi.Strides.Join

/-!
# Transferring the angular order to the other ends
-/

namespace Voronoi.Strides

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ContactOrder hiding value
open Stations
variable {b : Frame R3} {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}

/-- Change which endpoint supplies the normal. The margin at the
intermediate observation controls the final error. -/
theorem Joined.replace (u : Joined S b t i j k y)
    (mi : i ∈ S.M) (mj : j ∈ S.M) (mk : k ∈ S.M)
    (radius : S.r j ≤ 2*S.r k)
    (a₀ : 100000*‖S.Q i y-S.Q i x‖ ≤ t i)
    (a₁ : 100000*‖S.Q k y-S.Q k z‖ ≤ t j) :
    Move S b (t i) i x k z := by
  have r := S.positive_r _ mi
  have s := S.positive_r _ mj
  let v := value S b i y-value S b k y
  have w : 1000*‖normal S i y-normal S i x‖ ≤ v := by
    have d : 100000*S.r i*‖normal S i y-normal S i x‖ ≤ t i := by
      rw [mul_assoc,same_station mi,norm_sub_rev]
      exact a₀
    apply le_of_mul_le_mul_left _ r
    unfold v
    linarith only [u.first,d]
  have l : 500*‖normal S k z-normal S k y‖ ≤ v := by
    have d := same_station mk z y
    apply le_of_mul_le_mul_left _ s
    unfold v
    linarith only [u.next,d,a₁,mul_le_mul_of_nonneg_right radius
      (norm_nonneg (normal S k z-normal S k y))]
  have e := val_le b (S:=S) i i y x
  have f := val_le b (S:=S) k k z y
  have p := norm_nonneg (normal S i y-normal S i x)
  have h : v ≤ 2*(value S b i x-value S b k z) := by
    unfold v at *
    linarith only [w,l,e,f,p]
  refine ⟨?_,?_⟩
  · have t₀ := norm_sub_le_norm_sub_add_norm_sub (normal S i x) (normal S i y) (normal S k z)
    have t₁ := norm_sub_le_norm_sub_add_norm_sub (normal S i y) (normal S k y) (normal S k z)
    rw [norm_sub_rev (normal S i x) (normal S i y)] at t₀
    rw [norm_sub_rev (normal S k y) (normal S k z)] at t₁
    unfold v at *
    linarith only [u.turn,w,l,e,f,p,t₀,t₁]
  unfold v at h
  linarith only [u.first,mul_le_mul_of_nonneg_left h r.le]

/-- Comparison with an intermediate mark. The first and last labels
of the comparison may differ, as long as the line y is shared. -/
theorem compare (m : Measurements S a t)
    (p : S.Hit i x y) (q : S.Hit j z y) (u : S.Hit k z y)
    (first : Predicts S b t i y e) (mid : Predicts S b t j y e)
    (size : S.d i ≤ D) (span : 10*‖S.Q j y-S.Q i y‖ ≤ D)
    (near : 10*‖S.Q k y-S.Q j y‖ ≤ S.d j)
    (radius : S.r j ≤ 2*S.r k)
    (test : Large (S.r j) (S.r k) (t j) ‖normal S j y-normal S k y‖)
    (gap : 10^20*t i*D^2 ≤ t j*S.d i^2)
    (a₀ : 100000*‖S.Q i y-S.Q i x‖ ≤ t i)
    (a₁ : 100000*‖S.Q k y-S.Q k z‖ ≤ t j) :
    Move S (Angular.axes b e) (t i) i x k z := by
  have mi := p.mem
  let R := S.r j*S.d i^2/D^2
  have d := (S.positive_d _ mi).trans_le size
  have r : Range S i j y D R :=
    ⟨mi,p.right,q.mem,q.right,size,span,div_mul_cancel₀ _ (sq_pos_of_pos d).ne'⟩
  have w := mid.close q.mem q.right _ u.mem u.right near test
  have v := join r first w (m.pt _ mi) gap
  exact v.replace mi q.mem u.mem radius a₀ a₁

end
end Voronoi.Strides
