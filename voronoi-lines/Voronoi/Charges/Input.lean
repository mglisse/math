import Voronoi.Charges.Split

/-!
# Reduction to the three spatial regimes
-/

namespace Voronoi.Charges

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {p : Plot.Parameters χ}
variable {V : ℕ → Motion χ} {f g x y : ℕ → ℕ} {u v : ℕ → ℕ}
variable {D k n m b h F : ℕ} {c ε η J K R : ℝ}
open Tier
variable {d : ℕ}

open Plot Gate

def Enough (p : Plot.Parameters χ) :=
  ∀ u, Tier.Rate .height 2 u → ∃ v, Tier.Rate .height 2 v ∧ ∀ h, Task p h (u h) (v h)

theorem input (pv : Current.Profile .height V) (pz : Tier.Rate .height 0 p.angles.labels) (z : Enough p) :
    Guard.Bound (χ:=χ) (Needle.Input p.c p.J p.cut (10^40) 101) (Tier.Rate .height 2) := by
  obtain ⟨D,q⟩ := Spatial.packing (R3 × ℝ) 32
  obtain ⟨u,a,t⟩ := Launch.entrance p (D*2) pv pz
  obtain ⟨v,b,g⟩ := z u a
  obtain ⟨B,h⟩ := Plot.available (χ:=χ)
  refine ⟨_,((Rate.const 6).mul (cost_bound a b)).mul (.const B),?_⟩
  rintro S ⟨y,d,R,l⟩
  let f : Model S p := ⟨y,d,R,l⟩
  rw [← mul_assoc]
  apply (h f).pay
  rintro I j _ ⟨_,⟨s⟩⟩
  exact (route (g _) (t _ _ le_rfl) rfl q s).trans
    (Nat.mul_le_mul_right _ (card_le_card (support_mono j)))

end
end Voronoi.Charges
