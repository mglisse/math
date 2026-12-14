import Voronoi.Rate.Shift

/-!
# One window suffices in the mixed projection
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


open Context Exponent Exponent.Nearest

namespace Forward

open Series Count

variable {q l b : ℕ} {S : Sample R3} {G : TestGraph S q} {N : R3}
variable {K H p ξ u v M R D : ℝ} {w : Finset S.label → ℝ} {γ : Type}

open Mixed

variable {C η J μ σ : ℝ} {a : ℕ → ℝ} {r : Mixed.Ratios C c η}

theorem mixed_interior (d : Mixed.Context G N r ξ) (sep : Separation r ξ R)
    {tag : R3 → Fin b} {A : Series S (S.rad N) (m+1+2) K}
    (z : Record A G (Mixed.tag S N tag))
    {j : Fin (m+1)} (w : Window A 2 R j u v) (t : ℝ) (ht : t ∈ Icc u (2*v)) :
    Interior G N ξ R t := by
  refine d.interior sep (w.pos.trans_le ht.1)
    (fun e => ⟨_,z.hit 0 e,(w.low _ (z.inside 0 e)).trans ht.1⟩) ?_
  intro e
  have pr := (by linarith only [sep.two] : 0 ≤ R)
  exact ⟨_,z.hit (Fin.last (m+1+1)) e,
    (mul_le_mul_of_nonneg_left ht.2 pr).trans (w.high _ (z.inside _ _))⟩

theorem mixed_test (d : Mixed.Context G N r ξ) (first : Shift polar unitDir q k m)
    (cuts : Second q n) (budget : Precision r.lower r.upper J μ σ ξ (Mixed.count q n) a)
    (sep : Separation r ξ R) (pp : 2 ≤ p) (limit : 9/p ≤ ξ/2)
    {tag : R3 → Fin b} (close : Mixed.Mesh tag ξ)
    {A : Series S (S.rad N) (m+1+2) (room 2 R (p^k))}
    (z : Record A G (Mixed.tag S N tag)) : G.Leaf := by
  have cl : Cluster G.A ξ := by
    intro x y
    obtain ⟨e,rfl⟩ := G.usedL x
    obtain ⟨g,rfl⟩ := G.usedL y
    exact (close _ _ (G.A _).unit.le (G.A _).unit.le (congrArg Prod.fst (z.same 0 e g))).le
  have cr : Cluster G.B ξ := by
    intro x y
    obtain ⟨e,rfl⟩ := G.usedR x
    obtain ⟨g,rfl⟩ := G.usedR y
    exact (close _ _ (G.B _).unit.le (G.B _).unit.le
      (congrArg (fun t => t.2.1) (z.same 0 e g))).le
  have choose := window A (by norm_num) (by linarith only [sep.two])
    (one_le_pow₀ (by linarith only [pp])) (fun _ hi => d.pos hi)
  have samples (e) : ∃ i, S.Hit i (G.x e) (G.y e) ∧ Interior G N ξ R (S.rad N i) := by
    obtain ⟨j,l,v,w,_⟩ := choose ∅ (by simp)
    have h := w.within _ (z.inside (middle j) e)
    exact ⟨_,z.hit (middle j) e,mixed_interior d sep z w _
      ⟨h.1,by linarith only [h.2,w.pos,w.nonempty]⟩⟩
  obtain ⟨H,P,x,y,comp,cap,shift,left,right⟩ := d.families sep cl cr samples
  obtain ⟨cuts₁,size,all⟩ := first G N H r.upper r.lower p pp
  obtain ⟨j,l,v,w,safe⟩ := choose cuts₁ size
  let step := middle j
  have pv := w.pos.trans_le w.nonempty
  have endpt : v ≤ 2*v := by linarith only [pv]
  have inside (e) := w.within _ (z.inside step e)
  have region := mixed_interior d sep z w
  obtain ⟨e,_⟩ := G.exists_edge
  let v₀ := S.T N (z.take step e)
  have uv : ‖v₀‖ = 1 := d.away.unit r.pc (z.hit step e).mem

  have seen (t) (ht : t ∈ Icc v (2*v)) (g) (_ : g ∈ G.edges) :
      Hit G.A G.B (G.l g) (G.m g) N v₀ t H r.lower r.upper ξ := by
    have h := z.hit step g
    have δ := (close _ _ (d.away.unit r.pc h.mem).le uv.le
      (congrArg (fun t => t.2.2) (z.same step g e))).le
    have ht' : S.rad N (z.take step g) ∈ Icc l (2*v) :=
      ⟨(inside g).1,(inside g).2.trans endpt⟩
    obtain ⟨X,V,U,point,near,lo,hi,win⟩ := d.hit comp
      ⟨h,(region _ ht').short d.fine.pos⟩ δ
    obtain ⟨W,⟨Y,T,polar,big,high,ok⟩,move⟩ := all _ _ w.pos safe g _ ht' V
      ⟨X,U,point,lo,hi,win⟩ t ⟨(inside g).2.trans ht.1,ht.2⟩
    have m : ‖V-W‖ ≤ 9/p := move ()
    refine ⟨Y,W,T,polar,(norm_sub_le_norm_sub_add_norm_sub _ V _).trans ?_,big,high,ok⟩
    rw [norm_sub_rev W]
    linarith only [near,m,limit]
  have sub : Icc v (2*v) ⊆ {t | Interior G N ξ R t} :=
    fun t ht => region _ ⟨w.nonempty.trans ht.1,ht.2⟩
  have good := sub (show v ∈ Icc v (2*v) from ⟨le_rfl,endpt⟩)
  obtain ⟨u,rfl,sc,bw,rfl⟩ := Mixed.units d.axis.unit comp.pos pv
    ((cap _ good).trans budget.small) P
  rw [← bw] at sc seen good sub
  exact budget.interval_leaf Frame.euclidean comp.pos sc (cap _ good) (shift _ good)
    (S.flat d.axis.unit _) uv (left.subset sub) (right.subset sub)
    (fun e _ => comp.gaps e) G.usedLeft G.usedRight seen
    (cuts G u).sep (Mixed.many G n) G.exists_edge G.pair

end Forward


end Voronoi.Rate
