import Voronoi.RaySigns.Offsets

/-!
# A successful scale with stability on the whole measured interval
-/

namespace Voronoi.RaySigns

open Finset Exponent Exponent.Count Exponent.Nearest Angular AngularScale
open scoped Classical
noncomputable section

variable {E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m n q B : ℕ} {a b c d i j h l y z : α} {F G : α → α → Prop}
variable {V : Finset α} {left : α → Prop} {L : α → Site E} {f : Frame E}
variable {ε K θ r x t s A C : ℝ} {X Y v : E} {p : Polar.Parameters E q}

open Set

structure Safe (f : Frame E) (L : α → Site E) (V : Finset α) (A C : ℝ) : Prop where
  direction : ∀ i ∈ V, ∀ j ∈ V, ∀ t ∈ Icc A C, f.Stable ((L i).u-(L j).u) t
  offset : ∀ i ∈ V, ∀ j ∈ V, ∀ t ∈ Icc A C, f.Stable ((L i).p-(L j).p) t

/-- As in Spans.chosen, now retaining the stability of the entire
range and using it when checking the orientation of each pair. -/
theorem selected {a z : Fin n → ℝ} {V : Finset α} {F : α → α → Prop} {left : α → Prop} {ε : ℝ}
    (d : Decomposition E q) (small : V.card ≤ 9*q+6) (spans : Spans a z d.m)
    (many : d.count ≤ n) (L : α → Site E) (pe : 0 < ε)
    (orient : ∀ k, Safe f L V (a k) (z k) → ∀ i j, edge F left V i j →
      statistic f L (4*a k) i ≤ statistic f L (4*a k) j)
    (near : ∀ k, ∀ i ∈ V, Small f (L i) ε (4*a k))
    (hit : ∀ k, ∀ i j, edge F left V i j → ∃ t ∈ Icc (a k) (z k), ∃ r x,
      Point f V L i j ε t r x) :
    ∃ k, Safe f L V (a k) (z k) ∧ Chosen F left V f L (4*a k) d.factor ε := by
  choose cuts bound dec using fun i j => d.decompose V small f L i j ε pe
  obtain ⟨k,free,dir,off⟩ := spans.choose small many f L cuts bound
  have pos := spans.pos k
  have margin := spans.margin k
  have outer : Icc (4*a k/4) (4*(4*a k)) ⊆ Icc (a k) (z k) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have inner : Icc (4*a k/2) (2*(4*a k)) ⊆ Icc (a k) (z k) :=
    Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨k,⟨dir,off⟩,⟨by positivity,spans.size k,orient k ⟨dir,off⟩,near k,
    fun _ hi _ hj _ ht => dir _ hi _ hj _ (outer ht),
    fun _ hi _ hj _ ht => off _ hi _ hj _ (outer ht),?_⟩⟩
  intro i j e
  obtain ⟨R,W,r,w,actual⟩ := dec i j _ _ pos (free i e.1 j e.2.1) (hit k i j e)
  exact ⟨R,W,r.cont.mono inner,w.mono inner,fun t ht =>
    ⟨actual t (inner ht),d.comparison r pos (spans.wide _) margin ht⟩⟩

end
end Voronoi.RaySigns
