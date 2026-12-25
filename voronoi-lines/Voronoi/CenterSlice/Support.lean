import Voronoi.Exponent.ParabolicArc
import Voronoi.Exponent.PairOrder
import Voronoi.Log.Climb

/-!
# A supporting chord with a specified label on one side
-/

namespace Voronoi.CenterSlice

open Finset Exponent Exponent.Mixed
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {A : α → Site E} {B : β → Site E}
variable {i k : α} {j l : β} {f : Frame E}
variable {X Y P Q U N O : E} {t u s h a b c H : ℝ} {D : Site E}

/-- The selected line is nearest, with strict comparisons on its own side. -/
structure Top (A : α → Site E) (B : β → Site E) (i : α) (X : E) : Prop where
  left : ∀ k, i ≠ k → (A k).score X < (A i).score X
  right : ∀ j, (B j).score X ≤ (A i).score X

theorem flip (w : Win A B i j X) : Win B A j i X :=
  ⟨w.tie.symm,w.right,w.left⟩

theorem top (w : Win A B i j X) : Top A B i X := by
  refine ⟨w.left,fun l => ?_⟩
  rw [w.tie]
  by_cases d : j = l
  · rw [d]
  exact (w.right _ d).le

/-- This support inequality is strict at every center with a different
winning label on the same side. It holds on the chord up to, but
excluding, the opposite endpoint. -/
structure Supports (A : α → Site E) (B : β → Site E) (i : α) (X P : E) : Prop where
  best : Top A B i X
  strict : ∀ {k Y}, i ≠ k → Top A B k Y →
    (A i).score X + inner ℝ (Y-X) P < (A k).score Y

theorem subgradient (D : Site E) (X Y : E) :
    D.score X + inner ℝ (Y-X) (D.foot X) ≤ D.score Y := by
  rw [inner_sub_left]
  have f := D.power X
  unfold Site.foot at f ⊢
  linarith only [f,D.power_at Y (D.station X),sq_nonneg (D.station X-D.station Y)]

theorem Top.foot (d : Top A B i X) : Supports A B i X ((A i).foot X) :=
  ⟨d,fun h g => (subgradient _ _ _).trans_lt (g.left _ h.symm)⟩

end
end Voronoi.CenterSlice
