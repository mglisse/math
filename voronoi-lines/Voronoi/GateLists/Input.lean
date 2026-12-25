import Voronoi.GateLists.Route
import Voronoi.Charges.Split

/-!
# Reduction to bundles with actual records on both long pairs
-/

namespace Voronoi.GateLists

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths SpatialTree Tier Plot Tickets
open scoped Classical
noncomputable section

variable {d n m b h L J k q j F N : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a a' : ℕ → ℕ} {e : Bool} {i i' : Finset S.label}
variable {p : Plot.Parameters (some d)} {f : Plot.Model S p} {s : Plot.Scene f}
variable {w w' : s.Cell → ℕ} {u v r : Finset S.label → s.Cell} {D₁ : Finset S.label → ℝ}
variable {I I₁ : Finset (Finset S.label)} {r₁' : Finset S.label → s.Cell}
variable {K₀ D₂ n₀ : ℕ} {name : Finset S.label → ℕ} {best : Finset S.label → Finset S.label}
open Gate (Bundle Task Records split fine cost)

def Enough (p : Plot.Parameters (some d)) :=
  ∀ u, Rate .height 1 u → ∃ v, Rate .height 1 v ∧ ∀ h, Task p h (u h) (v h)

theorem input (cfg : StationRows.Setup d b J H G δ) (pc : p.c ≤ δ) (z : Enough p) :
    Guard.Bound (χ:=some d) (Needle.Input p.c p.J p.cut (10^40) 101)
      (Rate .height 1) := by
  obtain ⟨D,q⟩ := Spatial.packing (R3 × ℝ) 32
  obtain ⟨u,a,t⟩ := entrance cfg pc (D*2)
  obtain ⟨v,b,g⟩ := z u a
  obtain ⟨B,h⟩ := Plot.available (χ:=some d)
  refine ⟨_,((Rate.const 6).mul (Charges.cost_bound a b)).mul (.const B),?_⟩
  rintro S ⟨y,d,R,l⟩
  let f : Model S p := ⟨y,d,R,l⟩
  rw [← mul_assoc]
  apply (h f).pay
  rintro I j _ ⟨_,⟨s⟩⟩
  exact (route (g _) (t _ _ le_rfl) rfl q s).trans
    (Nat.mul_le_mul_right _ (card_le_card (support_mono j)))

end
end Voronoi.GateLists
