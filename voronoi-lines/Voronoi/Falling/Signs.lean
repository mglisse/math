import Voronoi.Windows
import Voronoi.FixedWidth.Later

/-!
# A large turn has one of two signs in a common frame
-/

namespace Voronoi.Falling

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}

/-- If the test detects the turn using V, read the same sign on the third
axis of a common frame. The choice of sign depends only on V. -/
def orient (W V : R3) := if 0 ≤ inner ℝ V W then W else -W

theorem unit (w : ‖W‖ = 1) (V : R3) : ‖orient W V‖ = 1 := by
  unfold orient
  split <;> simp [w]

private theorem read_turn (f : Frame R3) (v : ‖V‖ = 1)
    (wide : ‖X‖ ≤ 4*inner ℝ V X)
    (tiny : 20*(|inner ℝ X f.N|+|inner ℝ X f.T|) ≤ ‖X‖) :
    ‖X‖ ≤ 5*inner ℝ (orient f.e V) X := by
  have t := Local.third_component f (X:=X) v.le
  have b := (Local.axis_bound f.norme V).trans v.le
  have h : ‖X‖ ≤ 5*(inner ℝ X f.e * inner ℝ V f.e) := by
    linarith only [wide,tiny,(le_abs_self _).trans t]
  unfold orient
  rw [real_inner_comm f.e X] at h
  split
  next p =>
    rcases (norm_nonneg X).eq_or_lt with z|z
    · simp [norm_eq_zero.mp z.symm]
    have w : 0 ≤ inner ℝ f.e X := (pos_of_mul_pos_left
      (show 0 < inner ℝ f.e X * inner ℝ V f.e by linarith only [z,h]) p).le
    linarith only [h,mul_le_mul_of_nonneg_left (abs_le.mp b).2 w]
  next p =>
    rw [inner_neg_left]
    have w : inner ℝ f.e X ≤ 0 := by
      by_contra! deny
      linarith only [h,norm_nonneg X,mul_neg_of_pos_of_neg deny (lt_of_not_ge p)]
    linarith only [h,mul_le_mul_of_nonpos_left (abs_le.mp b).1 w]

private theorem normal_bound (q : ‖X‖ = 1) (l : ‖Y‖ = 1) (cap : ‖X-Y‖ ≤ 1/1000) :
    1000*|inner ℝ X (X-Y)| ≤ ‖X-Y‖ := by
  have e := norm_sub_sq_real X Y
  rw [q,l] at e
  rw [inner_sub_right,real_inner_self_eq_norm_sq,q,abs_of_nonneg
    (by linarith only [e,sq_nonneg ‖X-Y‖] : 0 ≤ (1:ℝ)^2-inner ℝ X Y)]
  linarith only [e,mul_le_mul_of_nonneg_right cap (norm_nonneg (X-Y)),norm_nonneg (X-Y)]

private theorem nearby (u : ‖U-V‖ ≤ 1/1000)
    (h : 1000*|inner ℝ U X| ≤ ‖X‖) :
    500*|inner ℝ X V| ≤ ‖X‖ := by
  rw [real_inner_comm V,← sub_sub_cancel (inner ℝ U X) (inner ℝ V X)]
  refine (mul_le_mul_of_nonneg_left (abs_sub ..) (by norm_num : (0:ℝ) ≤ 500)).trans ?_
  rw [← inner_sub_left]
  linarith only [h,(abs_real_inner_le_norm (U-V) X).trans
    (mul_le_mul_of_nonneg_right u (norm_nonneg X))]

structure Base (S : Sample R3 χ) (f : Frame R3) : Prop where
  direction : ∀ i ∈ S.M, ∀ x ∈ i, ‖(S.L x).u-f.N‖ ≤ 1/1000
  near : ∀ i ∈ S.M, ∀ x ∈ i, ‖ContactOrder.normal S i x-f.T‖ ≤ 1/1000

theorem base (r : Aligned S c) (u : Common S c) (small : 1000*c ≤ 1) :
    ∃ f, Base S f := by
  rcases S.M.eq_empty_or_nonempty with e|⟨i,m⟩
  · exact ⟨Frame.euclidean,fun _ h => (notMem_empty _ (e ▸ h)).elim,
      fun _ h => (notMem_empty _ (e ▸ h)).elim⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < i.card by rw [S.s.size i m]; omega)
  obtain ⟨f,N,T,_⟩ := Frame.euclidean.with_axes (S.L x).unit (norm_normal m hx)
    (normal_orth ..) 0
  refine ⟨f,?_,?_⟩
  · intro j mj y hy
    rw [N]
    linarith only [r _ mj _ hy _ m _ hx,small]
  intro j mj y hy
  rw [T]
  linarith only [u _ mj _ hy _ m _ hx,small]

theorem Base.turn {F : Frame R3} (b : Base S F)
    (h : FixedWidth.Match S i j x y H D) (p : FixedWidth.Probe S i x H V)
    (cap : ‖normal S i x-normal S j y‖ ≤ 1/1000) :
    ‖normal S i x-normal S j y‖ ≤ 5*inner ℝ
      (orient F.e (FixedWidth.look S i x V)) (normal S i x-normal S j y) := by
  refine read_turn F (p.unit h.pos) (h.sign p (by linarith only [cap])) ?_
  have u := nearby (b.direction _ h.first _ h.left) (X:=normal S i x-normal S j y)
    (by linarith only [h.low,norm_nonneg (normal S i x-normal S j y)])
  have r := nearby (b.near _ h.first _ h.left) (normal_bound
    (norm_normal h.first h.left) (norm_normal h.second h.right) cap)
  linarith only [u,r,norm_nonneg (normal S i x-normal S j y)]

end
end Voronoi.Falling
