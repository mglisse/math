import Voronoi.Exponent.GenericAxis

/-!
# A site point at the origin on a normalized height band
-/

namespace Voronoi.Exponent.NearFoot

open Set Finset Count Height Nearest
open scoped Classical

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {N M X Y : E} {i j : Finset S.label} {x y : S.label}
variable {α β K H C t d r δ η ε θ γ μ : ℝ} {q n b : ℕ}

structure Initial (S : Sample E χ) (N : E) (β θ : ℝ) : Prop where
  unit : ‖N‖ = 1
  diam : ∀ i ∈ S.M, S.d i ≤ θ
  hor : CloseAxis S N β
  near : SomeSmall S β
  height : ∀ i ∈ S.M, S.Z N i ∈ Icc (1:ℝ) 2

def Start (β θ : ℝ) (S : Sample E χ) := ∃ N, Initial S N β θ

structure Anchored (S : Sample E χ) (N : E) (β θ : ℝ) (j : Finset S.label) : Prop where
  unit : ‖N‖ = 1
  diam : ∀ i ∈ S.M, S.d i ≤ θ
  hor : CloseAxis S N (2*β)
  near : SomeSmall S (2*β)
  height : ∀ i ∈ S.M, S.Z N i ∈ Icc (3/4:ℝ) (9/4)
  mem : j ∈ S.M
  least : ∀ i ∈ S.M, S.d j ≤ S.d i
  zero : ∃ x ∈ j, S.Q j x = 0

def Root (β θ : ℝ) (S : Sample E χ) := S.M = ∅ ∨ ∃ N j, Anchored S N β θ j

theorem initial_at (big : 201 ≤ C) (ht : 2*C ≤ H) (tiny : 4 ≤ θ*H)
    (sm : SmallDiameter H S) (near : SomeSmall S β) (axis : Axis S N C)
    (hor : CloseAxis S N β) {D : ℝ} (pd : 0 < D) (w : ∀ i ∈ S.M, S.Z N i ∈ Icc D (2*D)) :
    Initial (S.scaled pd) N β θ := by
  refine ⟨axis.unit,?_,?_,?_,fun _ hi => by rw [Sample.scaled_Z]; exact normal_band pd (w _ hi)⟩
  · intro i hi
    rw [Sample.scaled_d,div_le_iff₀ pd]
    apply (mul_le_mul_iff_right₀ (show 0 < H by linarith only [big,ht])).mp
    linarith only [axis.small sm ht hi,(w i hi).2,mul_le_mul_of_nonneg_right tiny pd.le]
  · intro i hi
    rw [Sample.scaled_W,Sample.scaled_d,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hor i hi) pd.le
  · intro i hi
    obtain ⟨x,hx,t⟩ := near i hi
    refine ⟨x,hx,?_⟩
    rw [Sample.scaled_Q,Sample.scaled_d,← mul_div_assoc]
    exact div_le_div_of_nonneg_right t pd.le

theorem normalize (big : 201 ≤ C) (ht : 2*C ≤ H) (tiny : 4 ≤ θ*H)
    (s : HeightBand C H β β S) : Represents (Start β θ) S := by
  obtain ⟨sm,near,N,axis,hor,D,pd,w⟩ := s
  exact S.represents_inUnits 0 pd ⟨N,initial_at big ht tiny sm near axis hor pd w⟩

theorem Initial.anchor_at (pb : 0 < β) (small : β ≤ 1/1000) (cap : θ ≤ 1)
    (a : Initial S N β θ) (m : S.M.Nonempty) :
    ∃ O j, Anchored (S.inUnits O one_pos) N β θ j := by
  obtain ⟨j,hj,low⟩ := exists_min_image S.M S.d m
  obtain ⟨x,hx,near⟩ := a.near j hj
  let O := S.Q j x
  have move (i) (hi : i ∈ S.M) : ‖O‖ ≤ β*S.d i :=
    near.trans (mul_le_mul_of_nonneg_left (low i hi) pb.le)
  have size : ‖O‖ ≤ 1/1000 := near.trans
    ((mul_le_of_le_one_right pb.le ((a.diam j hj).trans cap)).trans small)
  let A := S.inUnits O one_pos
  have same (i) : A.d i = S.d i := div_one _
  have change (i) : A.X i = S.X i-O := by
    change Site.moved O 1 (S.X i) = _
    rw [Site.moved,inv_one,one_smul]
  refine ⟨O,j,a.unit,?_,?_,?_,?_,hj,?_,?_⟩
  · intro i hi
    rw [same]
    exact a.diam i hi
  · intro i hi
    rw [same,Sample.W,change,map_sub]
    exact (norm_sub_le _ _).trans ((add_le_add (a.hor i hi)
      ((h_bound a.unit _).trans (move i hi))).trans_eq (by ring))
  · intro i hi
    obtain ⟨y,hy,t⟩ := a.near i hi
    refine ⟨y,hy,?_⟩
    rw [same,Sample.shift,dist_eq_norm]
    exact (norm_sub_le _ _).trans ((add_le_add t (move i hi)).trans_eq (by ring))
  · intro i hi
    rw [Sample.Z,change,map_sub]
    have w := a.height i hi
    have d := abs_le.mp ((z_bound a.unit _).trans size)
    rw [Sample.Z] at w
    exact ⟨by linarith only [w.1,d.2],by linarith only [w.2,d.1]⟩
  · intro i hi
    rw [same,same]
    exact low i hi
  · refine ⟨x,hx,norm_eq_zero.mp ?_⟩
    rw [Sample.shift]
    exact dist_self _

theorem anchor (pb : 0 < β) (small : β ≤ 1/1000) (cap : θ ≤ 1)
    (s : Start β θ S) : Represents (Root β θ) S := by
  rcases S.M.eq_empty_or_nonempty with h|m
  · exact represents (.inl h)
  obtain ⟨N,a⟩ := s
  obtain ⟨O,j,w⟩ := a.anchor_at pb small cap m
  exact S.represents_inUnits O one_pos (.inr ⟨N,j,w⟩)

end Voronoi.Exponent.NearFoot
