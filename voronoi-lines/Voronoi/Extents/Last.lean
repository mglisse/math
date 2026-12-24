import Voronoi.Scale.Count
import Voronoi.Tilted.Count

/-!
# A cover for the final oblique case
-/

namespace Voronoi.Extents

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

open Tilted

theorem last (pv : Current.Profile .height V) (pz : Tier.Rate .height 0 P.labels) (p : Rising.Units P c ε η J 1) :
    ∃ f, Tier.Rate .height 2 f ∧ ∀ n : ℕ, 1 ≤ n → Guard.Pays (χ:=χ) (Tilted.Last n c J) (fun l => Tilted.fee n*f l) := by
  obtain ⟨f,s,y⟩ := Ratios.cover pv pz p
  refine ⟨_,(Tier.Rate.const 2000).mul s,?_⟩
  rintro n k S ⟨h,a,t,g⟩
  have v := h.cover k g (by linarith only [p.narrow])
  refine (y S a t _ g v).trans (Nat.mul_le_mul_left _ ?_)
  dsimp only
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (comparison _)

end
end Voronoi.Extents
