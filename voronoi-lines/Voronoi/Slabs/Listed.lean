import Voronoi.Slabs.Local

/-!
# Only one long and one short graph test for the scalar ranges
-/

namespace Voronoi.Slabs

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {I : Finset (Finset S.label)}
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
open Batch Propagation
variable {b : Frame R3} {zone : Zone} {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ}
variable {h L₀ K₀ : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
open Pointer
variable {big : Bool} {N₁ R₁ : ℤ}
open Scalar
open Voyage
variable {name : Finset S.label → ℕ} {S₀ : Finset S.label → ℝ}
variable {β₁ : Type} {q : Finset S.label → β₁} {b₁ C₁ H₀ : ℕ}

def LongTest (p : Plot.Parameters χ) (h b₁ C₁ : ℕ) :=
  ∀ {S : Sample R3 χ} {f : Model S p} {s : Scene f} {I : Finset (Finset S.label)}
    {zone b ε K₀ n} {β₁ : Type} {q : Finset S.label → β₁}, levels S.n = h →
    Hub s I zone b ε K₀ n q → ∀ e, (rows s I zone b q).Test (some e) b₁ C₁

def ShortTest (p : Plot.Parameters χ) (m H₀ h b₁ C₁ : ℕ) :=
  ∀ {S : Sample R3 χ} {f : Model S p} {s : Scene f} {I : Finset (Finset S.label)}
    {b ε K₀ n name S₀}, levels S.n = h →
    Rows s I b ε K₀ n m H₀ name S₀ → (rows s I .middle b name).Test none b₁ C₁

theorem first (l : LongTest p h b₁ C₁) (u : ShortTest p m H₀ h b₁ C₁) :
    Encounter.First p m h b₁ C₁ (loss H₀) := by
  intro S f s I b ε K₀ n eq c a
  apply (split c a H₀).map
  rintro J _ _ ⟨name,S₀,y⟩
  apply Encounter.first y.toFamily y.chosen y.paid
  rintro (_|e)
  · exact u eq y
  exact l eq (middle y.toClock y.near) e

theorem both (u₁ : Agreement.Bound depth₀ u)
    (l : ∀ h, LongTest p h b₁ (u h)) (v : ∀ h, ShortTest p m H₀ h b₁ (u h)) :
    Solves p .low depth₀ ∧ Solves p .middle depth₀ := by
  refine ⟨Encounter.low_bound b₁ u₁ ?_,Encounter.middle_bound b₁ u₁
    (fun h => first (l h) (v h)) ?_⟩
  · intro h S f s I b ε K₀ n eq c
    exact l h eq (small c)
  intro h S f s I b ε K₀ n eq c
  exact l h eq (middle c.toClock c.near)

end
end Voronoi.Slabs
