import Voronoi.Ratios.Cover
import Voronoi.Ratios.Filter
import Voronoi.Powers.Place

/-!
# Framed samples with bounded length classes
-/

namespace Voronoi.Scale

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
attribute [local instance] Exposure.geometry
open Transverse ContactOrder Breadth Paths
variable {ε : ℝ} {D : ℕ}
open Precision ShortPairs Powers

theorem framed (pv : Current.Profile .height V) (pz : Tier.Rate .height 0 P.labels) (p : Rising.Units P c ε η J 1) :
    ∃ f, Tier.Rate .height 2 f ∧ ∀ (S : Sample R3 χ) m, Flight.Framed (Law m) c J S →
      S.M.card ≤ (support S.M).card * ((m+1)*f (levels S.n)) := by
  obtain ⟨f,s,d⟩ := Ratios.cover pv pz p
  refine ⟨_,(Tier.Rate.const 2000).mul s,?_⟩
  rintro S m ⟨⟨a₀,h⟩,a,t,U,G,_⟩
  refine (d S a t _ G (h.cover G.toMeasurements)).trans (Nat.mul_le_mul_left _ ?_)
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by unfold Powers.shades; omega)

end
end Voronoi.Scale
