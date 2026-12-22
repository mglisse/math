import Voronoi.Endpoint.Parts

/-!
# Reducing portions of bounded width to disjoint paths
-/

namespace Voronoi.Endpoint

open Finset
open scoped Classical
noncomputable section

variable {ν β : Type} [PartialOrder ν] {u v w z : ν} {d b k R W : ℕ}

namespace Plot

variable {F G H : Plot ν} {s : Finset ν}

variable {height : ν → ℕ} {cell : ℕ → ν → β}

def row (F : Plot ν) (height : ν → ℕ) (cell : ℕ → ν → β) (u : ν) (t : ℕ) :=
  (F.nodes.filter fun v => F.top v = F.top u ∧ height v ≤ t).image (cell t)

def Narrow (F : Plot ν) (height : ν → ℕ) (cell : ℕ → ν → β) (k : ℕ) :=
  ∀ u ∈ F.nodes, ∀ t ≤ height (F.top u), (F.row height cell u t).card ≤ k

theorem mem_row {t : ℕ} {x : β} : x ∈ F.row height cell u t ↔
    ∃ v ∈ F.nodes, F.top v = F.top u ∧ height v ≤ t ∧ cell t v = x := by
  simp only [row,mem_image,mem_filter,and_assoc]

theorem Refines.row_sub (h : G.Refines F) (m : u ∈ G.nodes) (t : ℕ) :
    G.row height cell u t ⊆ F.row height cell u t := by
  intro x hx
  obtain ⟨v,a,e,l,rfl⟩ := mem_row.mp hx
  have p := (F.segment (h.1 m) (G.up m) (h.2 _ m)).2
  have q := (F.segment (h.1 a) (G.up a) (h.2 _ a)).2
  exact mem_row.mpr ⟨v,h.1 a,q.symm.trans ((congrArg _ e).trans p),l,rfl⟩

theorem deepest (F : Plot ν) (height : ν → ℕ) :
    ∃ a : ν → ν, ∀ u ∈ F.nodes, a (F.top u) ∈ F.nodes ∧
      F.top (a (F.top u)) = F.top u ∧ height (a (F.top u)) ≤ height u := by
  have h (u) (m : u ∈ F.roots) :
      ∃ v ∈ (F.nodes.filter fun w => F.top w = u),
        ∀ w ∈ F.nodes.filter (fun z => F.top z = u), height v ≤ height w :=
    exists_min_image _ height ⟨u,mem_filter.mpr (mem_roots.mp m)⟩
  choose! a ok lo using h
  refine ⟨a,fun u m => ?_⟩
  have v : F.top u ∈ F.roots := mem_image_of_mem _ m
  exact ⟨(mem_filter.mp (ok _ v)).1,(mem_filter.mp (ok _ v)).2,
    lo _ v u (mem_filter.mpr ⟨m,rfl⟩)⟩

/-- At each step peel off a path reaching the finest level in each portion.
It occupies a cell at every level used by any remaining subportion. -/
theorem paths [IsWood ν] [Fintype ν] (br : Branching ν b)
    (mono : Monotone height)
    (below : ∀ u v w t, u ≤ v → t ≤ height v → height w ≤ t →
      cell t u = cell t w → w ≤ v)
    (h : F.Narrow height cell k)
    (pay : ∀ G : Plot ν, G.Refines F → G.Paths → G.Cost R W) :
    F.Cost (series b R k) W := by
  induction k generalizing F with
  | zero =>
    have e : F.nodes = ∅ := by
      by_contra! p
      obtain ⟨u,m⟩ := p
      have q := h u m (height u) (mono (F.up m))
      exact q.not_gt (card_pos.mpr ⟨_,mem_row.mpr ⟨u,m,rfl,le_rfl,rfl⟩⟩)
    simp [Cost,e]
  | succ k ih =>
    obtain ⟨a,z⟩ := F.deepest height
    have q : F.Prefix (fun u => a (F.top u) ≤ u) := by
      intro u m l v r t
      rw [(F.segment m r t).2]
      exact l.trans r
    have p : (keep q).Paths := by
      intro u m v n e
      have x := (keep_mem.mp m).2
      have y := (keep_mem.mp n).2
      change F.top u = F.top v at e
      rw [← e] at y
      exact IsWood.compare x y
    apply peel br q (pay _ (keep_sub q) p)
    intro G g n
    apply ih _ (fun H a => pay H (a.trans g))
    intro u m t l
    have top := (F.segment (g.1 m) (G.up m) (g.2 _ m)).2
    have sub := g.row_sub (height := height) (cell := cell) m t
    have a1 := h u (g.1 m) t (l.trans (mono (g.2 _ m)))
    by_cases ne : (G.row height cell u t).Nonempty
    · obtain ⟨x,hx⟩ := ne
      obtain ⟨v,v1,y,up,_⟩ := mem_row.mp (sub hx)
      obtain ⟨h1,h2,h3⟩ := z v v1
      have meet := h3.trans up
      have strict : G.row height cell u t ⊂ F.row height cell u t := by
        refine (ssubset_iff_of_subset sub).mpr ⟨_,mem_row.mpr
          ⟨_,h1,h2.trans y,meet,rfl⟩,?_⟩
        intro o
        obtain ⟨w,mw,e,_,eq⟩ := mem_row.mp o
        have d := n _ (self m)
        rw [top,← y] at d
        exact d (below w _ _ t ((G.up mw).trans_eq e) l meet eq)
      exact Nat.le_of_lt_succ ((card_lt_card strict).trans_le a1)
    · simp [not_nonempty_iff_eq_empty.mp ne]

end Plot

end
end Voronoi.Endpoint
