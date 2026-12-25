import Voronoi.NormalLists.Separated
import Voronoi.Condense.Lists

/-!
# Normal lists on the long pairs
-/

namespace Voronoi.NormalLists

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder Anchors Spots Tickets Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q D F B C N : ℕ} {S : Sample R3 (some d)}
variable {ι : Type} {K G ε : ℝ} {a : Bool} {i j : Finset S.label} {u : ι → R3}
variable {I I₁ : Finset (Finset S.label)} {A : Finset R3} {f : Anchors.Grid A}
variable {s : ℕ} {small : s < 4} {flags : ℕ → R3 → Bool}
variable {l : Layout A I (feet S) ε F}
variable {e : Finset S.label → S.label × S.label} {t : Finset S.label → ι}
variable {p : Plot.Parameters (some d)} {a₁ : Trio (Finset S.label) S.label}
variable {H δ : ℝ}

open Plot Batch Beacon Glint Condense

theorem normal (d : ℕ) :
    ∃ u, Tier.Rate .height 1 u ∧
      ∀ {S : Sample R3 (some d)} {p : Plot.Parameters (some d)} {f : Model S p} {s : Scene f}
        {I : Finset (Finset S.label)} {zone K₀ n},
      Listed s I zone K₀ n → ∀ e, Prepared f I (long s e) (K₀*u (levels S.n)) := by
  obtain ⟨u,b,w⟩ := separated d
  exact ⟨_,(Tier.Rate.const 4).mul b,
    fun {S} _ _ _ _ _ _ _ z e => prepared (w (levels S.n) _ le_rfl) rfl z e⟩

end
end Voronoi.NormalLists
