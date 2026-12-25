import Voronoi.RankRows.Radius
import Voronoi.RunLists.Ends

/-!
# Local selection on a linear number of observations
-/

namespace Voronoi.RankRows

open Finset SpatialTree Exponent Exponent.Count Exponent.Spatial
open scoped Classical
noncomputable section

variable {U Z β : Type} [MetricSpace U] {S : Finset U} {f : Levels S}
variable {E W : Finset Z} {x y u v z : Z} {a : Bool} {V : Bool → Z → β}
variable {n m b h D j₀ k₀ : ℕ} {i j : Fin n} {l t : Fin (b+1)}
variable {K H G : ℝ} {w : Node f → ℕ} {O : Z → U} {X : Fin n → Z → Node f}

theorem setup (h : 1 ≤ H) (p : 1 ≤ G) : ∃ D, Setup R3 D H (gapSize H G) := by
  obtain ⟨D,s⟩ := Spatial.packing (R3 × ℝ) (H*gapSize H G+2)
  exact ⟨D,h,p.trans (enough_gap h p),s⟩

theorem select (c : Columns X V E w O H) (p : Setup U D H (gapSize H G))
    (cap : Strips.steps D b ≤ n) (pos : 1 ≤ G) :
    ∃ (r : Z → Fin n) (s : Fin b → Z → Fin n),
      (∀ z ∈ E, ∀ i, G*(X (r z) z).radius ≤ (X (s i z) z).radius) ∧
      NodeRings.Steps V E O (fun i z => (X (s i z) z).radius) G := by
  refine ⟨pick X cap 0,fun i => pick X cap i.succ,?_,steps c p cap pos⟩
  intro z m i
  exact (mul_le_mul_of_nonneg_right (enough_gap p.near pos) (Node.pos _).le).trans
    (c.along p cap m (Fin.succ_pos i))

theorem columns {ι α : Type} {I : Finset ι} {e : ι → α × α} {l : Z → α × α}
    {X : Fin n → Z → ι} {R : ι → ι → Prop} {q : ι → Node f}
    (ord : Branches.Traversal w) (g : RunLists.Observed I (w ∘ q) e R X V l E)
    (close : ∀ i, ∀ z ∈ E, dist (q (X i z)).center (O z) ≤ H*(q (X i z)).radius) :
    Columns (fun i z => q (X i z)) V E w O H :=
  ⟨ord,g.ord,close⟩

end
end Voronoi.RankRows
