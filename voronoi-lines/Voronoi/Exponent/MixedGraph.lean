import Voronoi.Exponent.MixedFamily
import Voronoi.Exponent.SeriesCodes

/-!
# From a coded series to the mixed graph exclusion

All analytic choices here are made after the codes and after the
bounded graph are fixed. The remaining cut inputs refer only to
bounded collections of strict pair tests.
-/

namespace Voronoi.Exponent.Mixed

open Height Finset Nearest Local Set
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {N : E} {q m n D b : ℕ} {G : TestGraph S q}
variable {C c η ξ J μ σ R : ℝ} {a : ℕ → ℝ} {r : Ratios C c η}

structure Cuts (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (q m D : ℕ) :
    Prop where
  first : ∀ {S : Sample E} (G : TestGraph S q) (N v : E) (H c K ξ : ℝ),
    FewCuts G.edges (fun e t => Hit G.A G.B (G.l e) (G.m e) N v t H c K ξ) m
  second : ∀ {S : Sample E} (G : TestGraph S q) (w : Units E),
    CutBound w.s (w.site ∘ G.A) (w.site ∘ G.B) G.edges G.l G.m D

def count (q D : ℕ) := D + ((9*q+6)^2+(9*q+6)^2) + 1

theorem many (G : TestGraph S q) (D : ℕ) :
    D + (Fintype.card G.I ^ 2 + Fintype.card G.J ^ 2) < count q D :=
  Nat.lt_succ_of_le (Nat.add_le_add_left
    (Nat.add_le_add (Nat.pow_le_pow_left G.capL 2) (Nat.pow_le_pow_left G.capR 2)) _)

noncomputable def tag {χ : Option ℕ} (S : Sample E χ) (N : E) (code : E → Fin b)
    (i : Finset S.label) (x y : S.label) :=
  (code (S.L x).u,code (S.L y).u,code (S.T N i))

def Mesh (code : E → Fin b) (ξ : ℝ) :=
  ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → code x = code y → ‖x-y‖ < ξ/2

theorem Context.exclude (d : Context G N r ξ) (seed : Frame E) (cuts : Cuts E q m D)
    (budget : Precision r.lower r.upper J μ σ ξ (count q D) a)
    (sep : Separation r ξ R) {code : E → Fin b} (close : Mesh code ξ)
    {A : Series S (S.rad N) (m+1+2) (2*R)}
    (z : Series.Choices A G (tag S N code)) : G.Leaf := by
  obtain ⟨L,U,w⟩ := A.windows (by norm_num) (by linarith only [sep.two])
    (fun _ hi => d.pos hi)
  have region (k) (t) (ht : t ∈ Icc (L k) (U k)) : Interior G N ξ R t := by
    refine d.interior sep ((w.pos k).trans_le ht.1)
      (fun e => ⟨_,z.hit 0 e,(w.past _ _ (z.inside 0 e)).trans ht.1⟩) ?_
    intro e
    have pr := (by linarith only [sep.two] : 0 ≤ R)
    exact ⟨_,z.hit (Fin.last (m+1+1)) e,
      (mul_le_mul_of_nonneg_left ht.2 pr).trans (w.future _ _ (z.inside _ _))⟩
  have inside (k) (e) := w.within k _ (z.inside (Series.middle k) e)
  have cl : Cluster G.A ξ := by
    intro x y
    obtain ⟨e,rfl⟩ := G.usedL x
    obtain ⟨f,rfl⟩ := G.usedL y
    exact (close _ _ (G.A _).unit.le (G.A _).unit.le
      (congrArg Prod.fst (z.same 0 e 0 f))).le
  have cr : Cluster G.B ξ := by
    intro x y
    obtain ⟨e,rfl⟩ := G.usedR x
    obtain ⟨f,rfl⟩ := G.usedR y
    exact (close _ _ (G.B _).unit.le (G.B _).unit.le
      (congrArg (fun t => t.2.1) (z.same 0 e 0 f))).le
  obtain ⟨H,P,u,v,comp,cap,shift,left,right⟩ := d.families sep cl cr
    (fun e => ⟨_,z.hit (Series.middle 0) e,region _ _ (inside _ _)⟩)
  obtain ⟨e,_⟩ := G.exists_edge
  let v₀ := S.T N (z.take 0 e)
  have uv : ‖v₀‖ = 1 := d.away.unit r.pc (z.hit 0 e).mem
  have seen (k) (_ : k ∈ Finset.univ) (f) (_ : f ∈ G.edges) :
      ∃ t ∈ Icc (L k) (U k), Hit G.A G.B (G.l f) (G.m f) N v₀ t H r.lower r.upper ξ := by
    have h := z.hit (Series.middle k) f
    have a := (close _ _ (d.away.unit r.pc h.mem).le uv.le
      (congrArg (fun t => t.2.2) (z.same (Series.middle k) f 0 e))).le
    exact ⟨_,inside k f,d.hit comp ⟨h,(region _ _ (inside k f)).short d.fine.pos⟩
      (a.trans (by linarith only [d.fine.pos]))⟩
  exact budget.blocks_leaf (T:={t | Interior G N ξ R t}) (b:=L)
    seed d.axis.unit comp.pos cap shift (S.flat d.axis.unit _) uv left right
    (fun e _ => comp.gaps e) G.usedLeft G.usedRight w.spans (fun i _ => w.pos i)
    (fun i _ => Icc_subset_Icc le_rfl (w.long i)) (fun k _ _ ht => region k _ ht) seen
    (cuts.first G _ _ _ _ _ _) (cuts.second G) (many G D) G.exists_edge G.pair

end Voronoi.Exponent.Mixed
