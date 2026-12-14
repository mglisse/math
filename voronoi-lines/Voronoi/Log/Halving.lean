import Voronoi.Log.Heavy

/-!
# The spatial rule with one free choice
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
open Spatial
variable {E : Type} [MetricSpace E] {S U V A : Finset E} {x y : E}
variable {K a : ℝ} {D B L : ℕ}
variable {p : Hierarchy ι E B L} {M : Finset ι} {i : ι}

/-- A hierarchy in which every division has a single possible
exception to the cell condition. -/
structure Halving (p : Hierarchy ι E B L) extends NetTree p.S where
  regular : ∀ U ⊆ p.S, toNetTree.Regular U (p.split U)

namespace Halving

open Budget

theorem adapted [Nonempty E] (pack : Packing E 6 D)
    (pn : 1 ≤ n) (key : ι → E) (size : M.card ≤ n^4) :
    ∃ p : Hierarchy ι E (D*2+1) 2, Adapted p M key (levels n) ∧ Nonempty (Halving p) := by
  obtain ⟨S,u,agree,inside,small,full⟩ := key_space key size pn
  obtain ⟨f⟩ := NetTree.exists_on S
  choose! split div reg using fun U (h : U ⊆ S) => f.split pack h
  exact ⟨⟨S,u,inside,split,div⟩,⟨agree,full,small.trans (levels_large n).le⟩,⟨f,reg⟩⟩

variable (f : Halving p)

/-- Charge an arrival when another occurrence in the parent lies
outside the cell of the child. We only need the separating scale. -/
def separated (M : Finset ι) (U V : Finset E) :=
  ∃ j ∈ M, p.key j ∈ U ∧ ∃ t, width V ≤ 4*f.scale t ∧
    ∀ x ∈ V, f.point t (p.key j) ≠ f.point t x

noncomputable def rule (M : Finset ι) : Rule p M 1 where
  interior := f.separated M
  ordinary U sub := by
    obtain ⟨T,reg⟩ := f.regular U sub
    have exc (V) (v : V ∈ p.split U) (big : 1 < V.card) (no : ¬f.separated M U V)
        (W) (w : W ∈ p.split U) (occ : (occupied p M W).Nonempty) (ne : V ≠ W) :
        V = T := by
      by_contra e
      obtain ⟨t,z,rfl⟩ := reg V v e big
      obtain ⟨y,hy⟩ := occ
      obtain ⟨⟨j,hj,rfl⟩,inw⟩ := mem_occupied.mp hy
      have u := (p.div _ sub).inside W w inw
      refine no ⟨j,hj,u,t,f.toNetTree.small sub z,?_⟩
      intro x m b
      exact ne ((p.div _ sub).unique v w
        (f.toNetTree.mem.mpr ⟨u,b.trans (f.toNetTree.mem.mp m).2⟩) inw)
    apply card_le_one.mpr
    intro V hv W hw
    obtain ⟨v,a,c,y⟩ := mem_filter.mp hv
    obtain ⟨w,b,d,z⟩ := mem_filter.mp hw
    by_contra ne
    exact ne ((exc V v a y W w d ne).trans (exc W w b z V v c (Ne.symm ne)).symm)

/-- Each paid step has an outside occurrence. At the finest of
the separating scales these occurrences have distinct centers. If
there are too many, some occurrence is far from the final key. -/
theorem witness (pack : Packing E (4*K+2) D) (pk : 0 < K)
    (r : Fin (D*2+1) → ℕ) (inc : StrictMono r)
    (paid : ∀ t, f.separated M (p.node (r t) i) (p.node (r t+1) i)) :
    ∃ j ∈ M, K*width (p.node (r (Fin.last (D*2))+1) i) ≤ dist (p.key j) (p.key i) ∧
      dist (p.key j) (p.key i) ≤ width (p.node (r 0) i) := by
  choose j hj inU level bound out using paid
  obtain ⟨a,_,low⟩ := exists_min_image univ level univ_nonempty
  let c (t) := f.point (level a) (p.key (j t))
  have distinct {t u} (lt : t < u) : c t ≠ c u := by
    intro eq
    exact out t _ (p.nested (inc lt) i (inU u))
      (f.toNetTree.coarser (low t (mem_univ _)) eq)
  have inj : Function.Injective c := by
    intro t u e
    exact le_antisymm (le_of_not_gt fun h => distinct h e.symm)
      (le_of_not_gt fun h => distinct h e)
  by_contra! no
  have cap := (monotone (p.nested (Nat.succ_le_succ (inc.monotone (Fin.le_last a))) i)).trans
    (bound a)
  have bd : (univ.image c).card ≤ D*2 := by
    refine f.toNetTree.local_count pack _ (p.key i) (t:=level a) ?_ ?_
    · intro x hx
      obtain ⟨t,_,rfl⟩ := mem_image.mp hx
      exact mem_image_of_mem _ (p.mem _)
    · intro x hx
      obtain ⟨t,_,rfl⟩ := mem_image.mp hx
      have far : dist (p.key (j t)) (p.key i) <
          K*width (p.node (r (Fin.last (D*2))+1) i) := by
        by_contra! ge
        exact (no (j t) (hj t) ge).not_ge (dist_le
          (p.nested (inc.monotone (Fin.zero_le t)) i (inU t)) (p.inside _ _).2)
      have near : dist (c t) (p.key (j t)) ≤ 2*f.scale (level a) := f.near _ _ (p.mem _)
      linarith only [mul_le_mul_of_nonneg_left cap pk.le,near,far,
        dist_triangle (c t) (p.key (j t)) (p.key i)]
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at bd
  omega


end Halving

end Voronoi.Log
