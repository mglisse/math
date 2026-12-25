import Voronoi.GateLists.Stock

/-!
# All lists before the final two cases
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

theorem route (z : Task p h n m) (t : Entrance p (D₂*2) h n) (eq : levels S.n = h)
    (q : Spatial.Packing (R3 × ℝ) 32 D₂) (s : Scene f) :
    S.M.card ≤ (support S.M).card * (6*Gate.cost n m) := by
  letI : Nonempty s.Cell := ⟨s.net.leaf 0⟩
  have tree : Branches.Tree s.Cell (D₂*2) := Node.tree q
  obtain ⟨w,w',o⟩ := Node.walks s.net.f
  obtain ⟨J,j,b,A,v⟩ := t.start.stock s eq tree o
  have y := stock z t eq q o j v
  have l : S.M.card ≤ f.R.width S.M * Gate.cost n m :=
    (b.trans (Nat.add_le_add_left y _)).trans_eq (by unfold Gate.cost; ring)
  exact l.trans ((Nat.mul_le_mul_right _ (Double.pairs f.roles.valid f.roles.triple)).trans_eq
    (by ring))

end
end Voronoi.GateLists
