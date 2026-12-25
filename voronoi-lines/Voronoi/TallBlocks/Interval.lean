import Voronoi.TallBlocks.Segment

/-!
# From a gap and a common interval to consecutive blocks
-/

namespace Voronoi.TallBlocks

open Finset Exponent Exponent.Count Exponent.Nearest
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {q n D : ℕ} {G : TestGraph S q} {K ξ r κ : ℝ}

open Set Local Height Tall
variable {u : Units E} {W Q R : Set E} {N X : E} {H c γ : ℝ} {i : G.I} {j : G.J}
open Metric

theorem interval {L U : ℝ} (prec : Fine K c γ ξ n) (many : Log.defects q D < n)
    (seed : Frame E) (unit : ‖N‖ = 1) (big : 1 ≤ K) (ph : 0 < H)
    (last : ∀ i j, Data N (G.sites j) (z N (G.sites i).p) H K)
    (ws : Narrow W ξ) (qs : Narrow Q ξ) (rs : Narrow R ξ)
    (apart : ∀ x ∈ Q, ∀ y ∈ R, γ ≤ ‖x-y‖) (g : Gap L U H K ξ)
    (all : ∀ t ∈ Icc L U, ∀ e ∈ G.edges, Tall.Hit N G.A G.B (G.l e) (G.m e) W Q R K c t)
    (cuts : ∀ w : Units E, CutsAt w G.A G.B G.edges G.l G.m D) : SixEdges.Blocks G := by
  obtain ⟨e,he⟩ := G.exists_edge
  have le : L ≤ U := by linarith only [g.length]
  obtain ⟨X,hx,mk⟩ := all L ⟨le_rfl,le⟩ e he
  obtain ⟨w,hn,ha,hb,hp⟩ := g.units unit (z N (G.sites (.inl (G.l e))).p)
  subst N
  have low : Low w X H K ξ := by
    refine ⟨hb,big,ph,mk.bound,?_,?_,?_,?_,?_⟩
    · exact hx.symm ▸ g.pos
    · exact hx.le.trans (le.trans g.cap)
    · rw [ha]; exact g.last
    · rw [ha,hx]; exact g.first
    · rw [ha]; exact g.tilt
  have data := last (.inl (G.l e))
  rw [← hp] at data
  have seg : Tall.Segment w X G.A G.B G.edges G.l G.m W Q R K c := by
    refine ⟨G.usedLeft,G.usedRight,?_⟩
    rw [hx,ha,add_sub_cancel]
    exact all
  have t := Log.Vertical.base seg low mk.center mk.left mk.right mk.win.tie ws qs rs
    (fun k => data (.inl k)) (fun k => data (.inr k))
  exact order seed prec many low mk.center ws (apart _ mk.left.mem _ mk.right.mem) t seg (cuts w)

omit [InnerProductSpace ℝ E] in
theorem separated {x y : E} (small : 4*ξ ≤ γ) (far : 2*γ ≤ ‖x-y‖) :
    ∀ a ∈ closedBall x (ξ/2), ∀ b ∈ closedBall y (ξ/2), γ ≤ ‖a-b‖ := by
  intro a ha b hb
  rw [← dist_eq_norm] at far ⊢
  linarith only [small,far,dist_triangle_left x y a,dist_triangle_right a y b,
    mem_closedBall.mp ha,mem_closedBall.mp hb,dist_nonneg (x:=a) (y:=x),dist_comm a b,dist_comm b y]

end
end Voronoi.TallBlocks
