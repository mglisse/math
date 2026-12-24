import Voronoi.Soft.Constants

/-!
# From the larger width to the width on either side
-/

namespace Voronoi.Soft

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
open ShortPairs
variable {w : Finset S.label → ℝ}
variable {D₀ : S.label → Prop}

def span (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) :=
  max ‖side S i x y‖ ‖side S i y x‖

def Large (S : Sample R3 χ) (K : ℝ) (i : Finset S.label) :=
  ∀ x ∈ i, ∀ y ∈ i, x ≠ y → S.d i ≤ K*ShortPairs.length S i x y ∨
    (Visits.width S i i*ShortPairs.length S i x y ≤ K*span S i x y*S.d i ∧
     gap S x y*S.d i ≤ K*span S i x y) ∨
    Visits.width S i i ≤ K*gap S x y*S.d i

theorem reverse (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) :
    span S i x y ≤ size S i x y + gap S x y*ShortPairs.length S i x y := by
  let N := (S.L x).u
  have v := Clusters.reverse_side (Bundle.orient S N) i y x
  rw [Clusters.side_face,Clusters.side_face,Clusters.len_face,length_comm] at v
  have q : ((S.L x).face N).u = N := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [Bundle.face_gap _ (S.L x).unit]
    exact le_antisymm (Bundle.gap_le.trans (by simp)) (Bundle.gap_nonneg _ _)
  have f : ‖((Bundle.orient S N).L x).u-((Bundle.orient S N).L y).u‖ = gap S x y := by
    change ‖((S.L x).face N).u-((S.L y).face N).u‖ = _
    rw [q,norm_sub_rev,Bundle.face_gap _ (S.L x).unit]
    rfl
  rw [f] at v
  refine max_le v (le_add_of_nonneg_right ?_)
  exact mul_nonneg (Bundle.gap_nonneg _ _) (norm_nonneg _)

structure Threshold (D K B : ℝ) : Prop where
  big : 1 ≤ D
  high : D ≤ K
  pb : 0 < B
  room : 64000000*scale B*D ≤ K

namespace Threshold

variable (b : Threshold D K B)
include b

theorem pk : 1 ≤ K := b.big.trans b.high

theorem raised (e : S.Hit i u v) (fast : a i ≤ D*gap S u v)
    (low : K*span S i u v ≤ gap S u v*S.d i) : Room S a (2*K) B i u v := by
  let T := S.d i/(1000000*scale B*D)
  have pd := S.positive_d _ e.mem
  have ps : 0 < scale B := by unfold scale; have := b.pb; positivity
  have p := one_pos.trans_le b.big
  have q := one_pos.trans_le b.pk
  have z : 0 < T := by unfold T; positivity
  have t : 1000000*scale B*D*T = S.d i := mul_div_cancel₀ _ (by positivity : 0 < 1000000*scale B*D).ne'
  refine ⟨T,?_,?_,?_⟩
  · unfold factor
    linarith only [mul_le_mul_of_nonneg_right b.room z.le,t,mul_pos q z]
  · have l := mul_le_mul_of_nonneg_left (le_max_left ‖side S i u v‖ ‖side S i v u‖) q.le
    apply le_of_mul_le_mul_left _ (show 0 < 1000000*scale B*D by positivity)
    have k := congrArg (fun t => gap S u v*t) t
    dsimp only at k
    unfold span at low
    linarith only [l,low,k,mul_le_mul_of_nonneg_right b.room (norm_nonneg (side S i u v))]
  rw [← t]
  linarith only [mul_le_mul_of_nonneg_right fast (mul_pos ps z).le]

theorem steady (e : S.Hit i u v) (s : 2*K*ShortPairs.length S i u v ≤ S.d i)
    (left : a i*ShortPairs.length S i u v ≤ K*span S i u v)
    (right : gap S u v*S.d i ≤ K*span S i u v) : Steady S a (2*K) i u v := by
  have d := S.positive_d _ e.mem
  have q : span S i u v ≤ 2*size S i u v := by
    apply le_of_mul_le_mul_right _ d
    linarith only [mul_le_mul_of_nonneg_right (reverse S i u v) d.le,
      mul_le_mul_of_nonneg_right s (show 0 ≤ span S i u v from le_max_of_le_left (norm_nonneg _)),
      mul_le_mul_of_nonneg_right right (length_pos e).le]
  have z := mul_le_mul_of_nonneg_left q (zero_le_one.trans b.pk)
  exact ⟨by linarith only [z,left],by linarith only [z,right]⟩

end Threshold

/-- Both choices of ordered endpoint are allowed. The old comparisons
suffice for a direction gap bounded by K times the relative width.
For a larger gap, compare the aspect ratio with the gap instead. -/
theorem both (t : Threshold D K B) (cap : 1000000000*(factor (2*K))^2*η ≤ 1)
    (w : a i*S.d i = Visits.width S i i) (b : Clusters.Cut S D η i x y z) (h : Large S D i)
    (e : S.Hit i u v) (m : Clusters.Away S z u) (n : Clusters.Away S z v) :
    Steady S a (2*K) i u v ∨ Room S a (2*K) B i u v := by
  have l := (b.rest _ (b.keep e.left m) _ (b.keep e.right n)).trans b.tiny
  have d := S.positive_d _ e.mem
  have r : 2*K ≤ 1000000000*(factor (2*K))^2 := by
    unfold factor
    nlinarith only [t.pk]
  have s : 2*K*ShortPairs.length S i u v ≤ S.d i := by
    linarith only [mul_le_mul_of_nonneg_right r (length_pos e).le,
      mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 1000000000*(factor (2*K))^2),
      mul_le_mul_of_nonneg_right cap d.le]
  have p := mul_le_mul_of_nonneg_right t.high (length_pos e).le
  have k := mul_pos (one_pos.trans_le t.pk) (length_pos e)
  have f := (h u e.left v e.right e.ne).resolve_left (by linarith only [p,k,s])
  rw [← w] at f
  rcases f with ⟨left,right⟩|fast
  · have g := mul_le_mul_of_nonneg_right t.high
      (show 0 ≤ span S i u v from le_max_of_le_left (norm_nonneg _))
    exact .inl (t.steady e s (by
      apply le_of_mul_le_mul_right _ d
      linarith only [left,mul_le_mul_of_nonneg_right g d.le]) (right.trans g))
  have a₀ := le_of_mul_le_mul_right fast d
  rcases le_total (K*span S i u v) (gap S u v*S.d i) with small|large
  · exact .inr (t.raised e a₀ small)
  have q : 0 ≤ gap S u v := Bundle.gap_nonneg _ _
  apply Or.inl
  apply t.steady e s _ large
  have y : D*ShortPairs.length S i u v ≤ S.d i := by linarith only [p,k,s]
  linarith only [large,mul_le_mul_of_nonneg_left y q,mul_le_mul_of_nonneg_right a₀ (length_pos e).le]

end
end Voronoi.Soft
