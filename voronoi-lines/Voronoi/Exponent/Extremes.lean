import Voronoi.Exponent.SmallGraph
import Voronoi.Exponent.PairOrder
import Voronoi.Exponent.Comparisons

/-!
# Consecutive labels with separated partners
-/

namespace Voronoi.Exponent.Nearest.TestGraph

open Finset Count
open scoped Classical

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {q : ℕ} {S : Sample E χ}

/-- At a fixed right endpoint a label that also occurs at a separated
right endpoint has to be first or last among the left labels. -/
theorem extremes (G : TestGraph S q) (R : S.label → S.label → Prop)
    (t : G.edge → ℝ) (left : Comparisons.Consecutive G.edges t G.l)
    (right : ∀ i j, R (G.j i) (G.j j) → Height.Split G.edges t G.m i j)
    (y : S.label) (U : Finset S.label)
    (hit : ∀ x ∈ U, G.Has x y ∧ ∃ z, G.Has x z ∧ R y z) :
    U.card ≤ 2 := by
  let Bad (x : G.edge) := G.y x = y ∧ G.x x ∈ U
  have no_mid (x c h : G.edge) (p : Bad x) (q : Bad c) (r : Bad h)
      (xc : G.x x ≠ G.x c) (ch : G.x c ≠ G.x h) (le : t x ≤ t c) (ge : t c ≤ t h) :
      False := by
    obtain ⟨z,⟨f,lc,rz⟩,far⟩ := (hit _ q.2).2
    have same := G.i.injective lc
    have a₁ : G.m x = G.m c := G.j.injective (p.1.trans q.1.symm)
    have a₂ : G.m h = G.m c := G.j.injective (r.1.trans q.1.symm)
    rw [← q.1,← rz] at far
    rcases right (G.m c) (G.m f) far with before|after
    · have lt := before h (mem_univ _) a₂ f (mem_univ _) rfl
      exact ch (congrArg G.i (left c (mem_univ _) h (mem_univ _) f (mem_univ _)
        ge lt.le same.symm))
    · have lt := after f (mem_univ _) rfl x (mem_univ _) a₁
      exact xc (congrArg G.i (same.symm.trans (left f (mem_univ _) x (mem_univ _) c (mem_univ _)
        lt.le le same)).symm)
  by_contra! h
  obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := Finset.two_lt_card_iff.mp h
  obtain ⟨x,rfl,hx⟩ := (hit _ hi).1
  obtain ⟨c,rfl,hc⟩ := (hit _ hj).1
  obtain ⟨z,rfl,hz⟩ := (hit _ hk).1
  have X : Bad x := ⟨hx,hi⟩
  have C : Bad c := ⟨hc,hj⟩
  have Z : Bad z := ⟨hz,hk⟩
  rcases le_total (t x) (t c) with e|e
  · rcases le_total (t c) (t z) with f|f
    · exact no_mid x c z X C Z ij jk e f
    rcases le_total (t x) (t z) with d|d
    · exact no_mid x z c X Z C ik jk.symm d f
    · exact no_mid z x c Z X C ik.symm ij d e
  · rcases le_total (t x) (t z) with f|f
    · exact no_mid c x z C X Z ij.symm ik e f
    rcases le_total (t c) (t z) with d|d
    · exact no_mid c z x C Z X jk ik.symm d f
    · exact no_mid z c x Z C X jk.symm ij.symm d e

end Voronoi.Exponent.Nearest.TestGraph
