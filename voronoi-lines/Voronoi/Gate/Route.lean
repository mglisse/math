import Voronoi.Gate.Stock

/-!
# Counting the original ordered triples on a common tree
-/

namespace Voronoi.Gate

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
variable {w w' : s.Cell → ℕ} {F n₁ n₂ D₁ D₂ : ℕ}
variable {B₀ : Stations.Data S.label} {π : ℕ → ℕ} {M₀ D₃ : ℕ}
variable {q₁ : Finset S.label → s.Cell} {d₁ : Finset S.label → ℝ}
variable {V : Motion χ}
open Plot.Model
local notation "D₀[" i "]" => Model.diam (S:=S) i
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}
open Dial
variable {h N L₀ K₀ B k : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}

theorem route (z : Task p h n m) (t : Entrance p (D₁*2) h n) (eq : levels S.n = h)
    (q : Spatial.Packing (R3 × ℝ) 32 D₁) (s : Scene f) :
    S.M.card ≤ (support S.M).card * (6*cost n m) := by
  letI : Nonempty s.Cell := ⟨s.net.leaf 0⟩
  have tree : Branches.Tree s.Cell (D₁*2) := Node.tree q
  obtain ⟨w,w',o⟩ := Node.walks s.net.f
  have u := Shelter.launch (s:=s) (t.start s eq o)
  obtain ⟨J,j,b,A,v,_⟩ := u.obtain tree o f.roles.valid
  have y := stock z t eq q o j v
  have l : S.M.card ≤ f.R.width S.M * cost n m :=
    (b.trans (Nat.add_le_add_left y _)).trans_eq (by unfold cost; ring)
  exact l.trans ((Nat.mul_le_mul_right _ (Double.pairs f.roles.valid f.roles.triple)).trans_eq
    (by ring))

end
end Voronoi.Gate
