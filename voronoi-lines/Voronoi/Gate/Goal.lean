import Voronoi.Gate.Start

/-!
# The reduction to the new estimate on a bundle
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

theorem input (V : Motion χ) (pv : ∀ b, Agreement.Bound depth₀ (V.price b))
    (pz : Agreement.Bound (depth₀+1) p.angles.labels) (z : Enough p depth₀) :
    Guard.Bound (χ:=χ) (Needle.Input p.c p.J p.cut (10^40) 101)
      (Agreement.Bound depth₀) := by
  obtain ⟨D,q⟩ := Spatial.packing (R3 × ℝ) 32
  obtain ⟨u,a,t⟩ := entrance p V (D*2) pv pz
  obtain ⟨v,b,g⟩ := z u a
  obtain ⟨B,h⟩ := Plot.available (χ:=χ)
  refine ⟨_,((Agreement.Bound.const 6).mul (cost_bound a b)).mul (.const B),?_⟩
  rintro S ⟨y,d,R,l⟩
  let f : Model S p := ⟨y,d,R,l⟩
  rw [← mul_assoc]
  apply (h f).pay
  rintro I j _ ⟨_,⟨s⟩⟩
  exact (route (g _) (t _ _ le_rfl) rfl q s).trans
    (Nat.mul_le_mul_right _ (card_le_card (support_mono j)))

theorem result (V : Motion χ) (pv : ∀ b, Agreement.Bound depth₀ (V.price b))
    (pz : Agreement.Bound (depth₀+1) p.angles.labels) (z : Enough p depth₀) :
    Guard.Bound (χ:=χ) Needle.Three (Agreement.Bound depth₀) :=
  Needle.reduce V (pv _) (Recursive.earlier pz) p.units (Ticks.pos p.depth)
    (by norm_num : (1:ℝ) ≤ 10^40) (by decide : 1 ≤ 101)
    (Needle.patterns (by linarith only [p.units.narrow]) (by norm_num) (input V pv pz z))

end
end Voronoi.Gate
