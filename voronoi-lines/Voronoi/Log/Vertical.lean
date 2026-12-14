import Voronoi.Log.FarArc
import Voronoi.Log.CloseArc
import Voronoi.Exponent.TallGraph

/-!
# Vertical segments need only one common tie, even if it loses on some tests
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
open Set Nearest Local Height Tall
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {G : TestGraph S q} {C : TestGraph S q → Prop}
variable {u : Units E} {W Q R : Set E} {N X : E} {H K c ξ M T : ℝ} {D : ℕ}
variable {x y : S.label} {i : G.I} {j : G.J}

namespace Vertical

theorem base (s : Tall.Segment u X G.A G.B G.edges G.l G.m W Q R K c)
    (low : Low u X H K ξ) (center : Height.h u.s.N X ∈ W)
    (l : Contact u.s.N X (G.A i) Q K c) (r : Contact u.s.N X (G.B j) R K c)
    (tie : (G.A i).score X = (G.B j).score X)
    (ws : Narrow W ξ) (qs : Narrow Q ξ) (rs : Narrow R ξ)
    (left : ∀ k, Data u.s.N (G.A k) u.base H K)
    (right : ∀ k, Data u.s.N (G.B k) u.base H K) :
    AtBase u X G.A G.B i j H K c ξ := by
  have atX : z u.s.N X ∈ Icc (z u.s.N X) (z u.s.N X+u.A) := ⟨le_rfl,le_add_of_nonneg_right u.pa.le⟩
  refine ⟨low,⟨left,l.foot,l.depth,?_⟩,
    ⟨right,r.foot,r.depth,?_⟩,tie,G.proper X⟩
  · intro k
    obtain ⟨y,hy,rfl⟩ := s.usedLeft k
    obtain ⟨Y,ht,mk⟩ := s.hit _ atX _ hy
    exact foot_box u.s.unit ht (ws _ mk.center _ center) (qs _ mk.left.mem _ l.mem)
  · intro k
    obtain ⟨y,hy,rfl⟩ := s.usedRight k
    obtain ⟨Y,ht,mk⟩ := s.hit _ atX _ hy
    exact foot_box u.s.unit ht (ws _ mk.center _ center) (rs _ mk.right.mem _ r.mem)

theorem order (seed : Frame E) (prec : Tall.Precision K c ξ n)
    (low : Low u X H K ξ) (center : Height.h u.s.N X ∈ W) (ws : Narrow W ξ)
    (depth : c ≤ ‖rad u.s.N X (S.L x)‖)
    (data : ∀ G, C G → ∃ i j, G.i i = x ∧ G.j j = y ∧
      AtBase u X G.A G.B i j H K c ξ ∧
      Tall.Segment u X G.A G.B G.edges G.l G.m W Q R K c ∧
      CutsAt u G.A G.B G.edges G.l G.m D) :
    Panel C (Fin n) (defects q D) := by
  obtain ⟨J,μ,σ,γ,a,big,len,close,fine,sm,small,L,η,δ,w,b,len',far,fx,sm'⟩ := prec
  rcases le_total ‖axis u.s.N X (S.L x)-axis u.s.N X (S.L y)‖ γ with gap|gap
  · have ⟨_,_,_,_,choice⟩ := close
    let V := rad u.s.N X (S.L x)
    have pj : 0 < J := by linarith only [big]
    have lo : 1/J ≤ ‖V‖ := len.trans depth
    have pr := (one_div_pos.mpr pj).trans_le lo
    obtain ⟨g,gn,gt,ge⟩ := Tall.frame u.s seed pr (rad_hor u.s.unit X (S.L x))
    have dir : Transverse g u.s.N 1 0 :=
      ⟨by rw [one_smul,zero_smul,add_zero,gt],zero_lt_one,le_rfl,by norm_num⟩
    have v : 1/J ≤ 1 := by rw [div_le_iff₀ pj]; linarith
    let key := fun i : Fin n => Local.slope u.s g (u.query X) u.s.N (a i.val*1) ∘ u.site ∘ S.L
    refine ⟨key,key,?_⟩
    intro G h
    obtain ⟨i,j,rfl,rfl,t,s,cuts⟩ := data G h
    have wins := s.wins (n:=n) low center ws sm choice.list.pos choice.list.unit
    let F := Sum.elim (u.site ∘ G.A) (u.site ∘ G.B)
    have eq (k : G.I ⊕ G.J) : F k = u.site (Sum.elim G.A G.B k) := by cases k <;> rfl
    have bv (k : G.I ⊕ G.J) (_ : k ∈ Finset.univ) : ‖u.s.v (F k)‖ ≤ J := by
      cases k with
      | inl a => exact (t.low.vector (t.left.data a)).trans big
      | inr b => exact (t.low.vector (t.right.data b)).trans big
    have aligned (k : G.I ⊕ G.J) (_ : k ∈ Finset.univ) :
        Aligned g.N (u.s.A (F k) (u.query X)) J μ := by
      refine ⟨‖V‖,?_,?_⟩
      · rw [mul_comm]
        exact (div_le_iff₀ pj).mp lo
      rw [gn,← Frame.dir_eq pr]
      cases k with
      | inl a =>
        exact (t.left.residual t.low a).trans
          ((le_add_of_nonneg_right ((norm_nonneg _).trans gap)).trans fine)
      | inr b => exact (t.right.close t.low b ((norm_sub_rev _ _).le.trans gap)).trans fine
    refine Tight.arc (G:=G) u.site ⟨_,_,_,_,choice⟩ wins.join v (by linarith only [big])
      (by rw [one_smul]) (by rw [norm_zero];exact pj.le) dir u.s.unit v ge.ge bv aligned
      ?_ ?_ cuts.close
    · intro k _ y _ ne
      change (F k).foot _ ≠ (F y).foot _
      rw [eq,eq]
      exact shifted_skew u X (t.proper.skew k y ne)
    · intro k _ y _ ne
      change -1 < inner ℝ (F k).u (F y).u ∧ inner ℝ (F k).u (F y).u < 1
      rw [eq,eq]
      exact t.proper.angles k y ne
  · have ⟨_,_,_,_,_,_,choice⟩ := far
    have pj : 0 < L := by linarith only [b.big]
    refine Distant.panel u.site ⟨_,_,_,_,_,_,choice⟩ seed
      (s:=u.s) (O:=u.query X) (U:=u.s.N) (W:=0) (Q:=axis u.s.N X (S.L x))
      (R:=axis u.s.N X (S.L y)) (P:=rad u.s.N X (S.L x)) (T:=rad u.s.N X (S.L y))
      (b.sep.trans gap) ?_ ?_ ?_ ?_ ?_
    · rw [real_inner_comm,← alt,map_sub,Tall.axis,Tall.axis,Height.right u.s.unit,Height.right u.s.unit,sub_zero]
    · rw [u.s.unit,div_le_iff₀ pj]
      linarith only [b.big]
    · rw [u.s.unit]
      linarith only [b.big]
    · rw [norm_zero]
      exact pj.le
    intro G h
    obtain ⟨i,j,rfl,rfl,t,s,cuts⟩ := data G h
    have lg := t.low.margin (t.left.data i) (t.right.data j) t.tie (small.trans gap)
    have rg := t.low.margin (t.right.data j) (t.left.data i) t.tie.symm
      ((small.trans gap).trans_eq (norm_sub_rev _ _))
    rw [← neg_sub,norm_neg,inner_neg_left,abs_neg] at rg
    have lhs := t.left.base t.low b len' gap lg fx
      (fun k a ne => t.proper.skew (.inl k) (.inl a) (fun h => ne (Sum.inl.inj h)))
    have rhs := t.right.base t.low b len' gap rg fx
      (fun k a ne => t.proper.skew (.inr k) (.inr a) (fun h => ne (Sum.inr.inj h)))
    exact ⟨s.wins low center ws sm' choice.list.pos choice.list.unit,lhs,rhs,cuts.sep⟩


theorem interval {L U : ℝ} (prec : Tall.Precision K c ξ n)
    (seed : Frame E) (unit : ‖N‖ = 1) (big : 1 ≤ K) (ph : 0 < H)
    (last : ∀ G, C G → ∀ i j, Data N (G.sites j) (z N (G.sites i).p) H K) (pin : ∀ G, C G → Has G x y)
    (ws : Narrow W ξ) (qs : Narrow Q ξ) (rs : Narrow R ξ) (g : Gap L U H K ξ)
    (all : ∀ G, C G → ∀ t ∈ Icc L U, ∀ e ∈ G.edges,
      Tall.Hit N G.A G.B (G.l e) (G.m e) W Q R K c t)
    (cuts : ∀ G : TestGraph S q, ∀ w : Units E, CutsAt w G.A G.B G.edges G.l G.m D) :
    Panel C (Fin n) (defects q D) := by
  refine Panel.nonempty ?_
  intro G₀ h₀
  obtain ⟨e,ex,ey⟩ := pin G₀ h₀
  have le : L ≤ U := by linarith only [g.length]
  obtain ⟨X,hx,mk⟩ := all G₀ h₀ L ⟨le_rfl,le⟩ e (mem_univ _)
  have l : Contact N X (S.L x) Q K c := ex ▸ mk.left
  have r : Contact N X (S.L y) R K c := ey ▸ mk.right
  have tie : (S.L x).score X = (S.L y).score X := by rw [← ex,← ey]; exact mk.win.tie
  obtain ⟨w,hn,ha,hb,hp⟩ := g.units unit (z N (S.L x).p)
  subst N
  have low : Low w X H K ξ := by
    refine ⟨hb,big,ph,mk.bound,?_,?_,?_,?_,?_⟩
    · exact hx.symm ▸ g.pos
    · exact hx.le.trans (le.trans g.cap)
    · rw [ha]; exact g.last
    · rw [ha,hx]; exact g.first
    · rw [ha]; exact g.tilt
  refine order (x:=x) (y:=y) (Q:=Q) (R:=R) seed prec low mk.center ws l.depth ?_
  intro G h
  obtain ⟨a,ax,ay⟩ := pin G h
  have data := last G h (.inl (G.l a))
  have eq : G.sites (.inl (G.l a)) = S.L x := congrArg S.L ax
  rw [eq,← hp] at data
  have seg : Tall.Segment w X G.A G.B G.edges G.l G.m W Q R K c := by
    refine ⟨G.usedLeft,G.usedRight,?_⟩
    rw [hx,ha,add_sub_cancel]
    exact all G h
  refine ⟨G.l a,G.m a,ax,ay,?_,seg,cuts G w⟩
  have e : G.B (G.m a) = S.L y := congrArg S.L ay
  have eq' : G.A (G.l a) = S.L x := eq
  exact base seg low mk.center (eq'.symm ▸ l) (e.symm ▸ r)
    (by change (G.sites (.inl (G.l a))).score X = _; rwa [eq,e]) ws qs rs
    (fun k => data (.inl k)) (fun k => data (.inr k))

end Vertical

end Voronoi.Log
