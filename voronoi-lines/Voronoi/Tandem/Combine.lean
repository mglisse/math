import Voronoi.Tandem.Colors

/-!
# Combining all the fibers after one common coloring
-/

namespace Voronoi.Tandem

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Ribbon Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i j : Finset S.label}
variable {E F : Type} {T : R3 → E} {u : Finset S.label → E}
variable {w : Finset S.label → ℝ} {a b m n C L : ℕ} {R K J : ℝ} {f g x y : ℕ → ℕ}
variable {V : ℕ → Motion χ} {Q : Sample R3 χ → Prop}

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace F] [Nonempty F]

theorem combine (p : Overlay.Test S.M u n K C) (k : 2 ≤ K)
    (d : ∀ i ∈ S.M, Draw F b J L m (S.piece u i)) :
    Draw (E × F) (b+1+n) (max K J) (max C L) m S := by
  obtain ⟨c,h,t⟩ := colors d
  refine ⟨c,h,?_⟩
  intro I s _ z
  apply ((p.sub s).gap (le_max_left K J)).refine (k.trans (le_max_left ..))
  intro i r
  obtain ⟨v,q,w⟩ := t _ s z _ r
  exact ⟨v,q.gap (le_max_right ..),w⟩

end
end Voronoi.Tandem
