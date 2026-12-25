import Voronoi.TallBlocks.Frame
import Voronoi.Log.Vertical

/-!
# A separated base pair orders a whole segment
-/

namespace Voronoi.TallBlocks

open Finset Exponent Exponent.Count Exponent.Nearest
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {q n D : ℕ} {G : TestGraph S q} {K ξ r κ : ℝ}

open Set Local Height Tall
variable {u : Units E} {W Q R : Set E} {N X : E} {H c γ : ℝ} {i : G.I} {j : G.J}

/-- For a fixed separation the close-contact constants are unnecessary. -/
def Fine (K c γ ξ : ℝ) (n : ℕ) : Prop :=
  4*ξ ≤ γ ∧ ∃ (L η δ : ℝ) (b : ℕ → ℝ), Bounds K γ L ∧ 1/L ≤ c ∧
    Uniform L η δ n b ∧ 3*ξ ≤ η ∧ ξ ≤ δ

theorem fine (K : ℝ) (pg : 0 < γ) (gc : γ ≤ c) (n : ℕ) :
    ∃ ξ, 0 < ξ ∧ Fine K c γ ξ n := by
  obtain ⟨L,h⟩ := bounds K pg
  obtain ⟨b,η,δ,pe,pd,_,_,g⟩ := uniform n (show 1 ≤ L by linarith only [h.big])
  let ξ := min (γ/4) (min (η/3) δ)
  have q : ξ ≤ γ/4 := min_le_left _ _
  have t : ξ ≤ min (η/3) δ := min_le_right _ _
  exact ⟨ξ,by unfold ξ; positivity,by linarith only [q],L,η,δ,b,h,h.sep.trans gc,g,
    by linarith only [t.trans (min_le_left _ _)],t.trans (min_le_right _ _)⟩

theorem order (seed : Frame E) (prec : Fine K c γ ξ n)
    (many : Log.defects q D < n)
    (low : Low u X H K ξ) (center : Height.h u.s.N X ∈ W) (ws : Narrow W ξ)
    (gap : γ ≤ ‖axis u.s.N X (G.A i)-axis u.s.N X (G.B j)‖)
    (t : AtBase u X G.A G.B i j H K c ξ)
    (s : Tall.Segment u X G.A G.B G.edges G.l G.m W Q R K c)
    (cuts : CutsAt u G.A G.B G.edges G.l G.m D) : SixEdges.Blocks G := by
  obtain ⟨small,L,η,δ,w,b,len',far,fx,sm'⟩ := prec
  have ⟨_,_,_,_,_,_,choice⟩ := far
  have pj : 0 < L := by linarith only [b.big]
  refine distant (G:=G) u.site ⟨_,_,_,_,_,_,choice⟩ seed
    (s:=u.s) (O:=u.query X) (U:=u.s.N) (W:=0) (Q:=axis u.s.N X (G.A i))
    (R:=axis u.s.N X (G.B j)) (P:=rad u.s.N X (G.A i)) (T:=rad u.s.N X (G.B j))
    (b.sep.trans gap) ?_ ?_ ?_ ?_ many ?_
  · rw [real_inner_comm,← alt,map_sub,Tall.axis,Tall.axis,Height.right u.s.unit,Height.right u.s.unit,sub_zero]
  · rw [u.s.unit,div_le_iff₀ pj]
    linarith only [b.big]
  · rw [u.s.unit]
    linarith only [b.big]
  · rw [norm_zero]
    exact pj.le
  have lg := t.low.margin (t.left.data i) (t.right.data j) t.tie (small.trans gap)
  have rg := t.low.margin (t.right.data j) (t.left.data i) t.tie.symm
    ((small.trans gap).trans_eq (norm_sub_rev _ _))
  rw [← neg_sub,norm_neg,inner_neg_left,abs_neg] at rg
  have lhs := t.left.base t.low b len' gap lg fx
    (fun k a ne => t.proper.skew (.inl k) (.inl a) (fun h => ne (Sum.inl.inj h)))
  have rhs := t.right.base t.low b len' gap rg fx
    (fun k a ne => t.proper.skew (.inr k) (.inr a) (fun h => ne (Sum.inr.inj h)))
  exact ⟨s.wins low center ws sm' choice.list.pos choice.list.unit,lhs,rhs,cuts.sep⟩

end
end Voronoi.TallBlocks
