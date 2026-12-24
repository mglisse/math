import Voronoi.Ratios.Paths
import Voronoi.Ratios.Valid
import Voronoi.Receipts.Subsets

/-!
# Paying for a cover by length classes
-/

namespace Voronoi.Ratios

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
open Tier (Cost Rate)
attribute [local instance] Exposure.geometry
open Transverse ContactOrder Breadth Paths
variable {ε : ℝ} {D : ℕ}

open Powers (Cover)

theorem cover (pv : Current.Profile .height V) (pz : Tier.Rate .height 0 P.labels) (p : Rising.Units P c ε η J 1) :
    ∃ f, Tier.Rate .height 2 f ∧ ∀ (S : Sample R3 χ) a t l, Paths.Group S c J a t → Cover S t l →
      S.M.card ≤ (support S.M).card * ((l+1)*f (levels S.n)) := by
  obtain ⟨f,s,d⟩ := paths pv pz p
  obtain ⟨u,v,b⟩ := Receipts.bills (χ:=χ) (P:=Powers.test) Powers.keep valid
  refine ⟨_,(v.add (Rate.const 1)).mul s,?_⟩
  intro S a t l G h
  refine (d S a t _ G (h.carry b)).trans (Nat.mul_le_mul_left _ ?_)
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by nlinarith)

end
end Voronoi.Ratios
