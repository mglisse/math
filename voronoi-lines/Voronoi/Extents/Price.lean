import Voronoi.Scale.Count
import Voronoi.Lengths.Price

/-!
# From the two-scale estimate to the length bound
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

open Lengths

theorem bound (pv : Current.Profile .height V) (pz : Tier.Rate .height 0 P.labels) (p : Rising.Units P c ε η J 1) :
    ∃ f, Tier.Rate .height 2 f ∧ ∀ n : ℕ, Guard.Pays (χ:=χ) (Lengths.Last n c J)
      (fun l => Lengths.fee n*f l) := by
  obtain ⟨f,s,y⟩ := Scale.count pv pz p
  refine ⟨_,(Tier.Rate.const 4592).mul s,?_⟩
  intro n S h
  have cost : Guard.Pays (χ:=χ) (Lengths.Last n c J) (fun l => tags n*f l) := by
    apply (y (exponent n)).layers (fun _ => tags n)
    rintro T ⟨a,t,d⟩
    exact classes d
  refine (cost S h).trans (Nat.mul_le_mul_left _ ?_)
  dsimp only
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (Lengths.last _)

end
end Voronoi.Extents
