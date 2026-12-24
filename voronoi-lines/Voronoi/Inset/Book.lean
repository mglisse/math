import Voronoi.Inset.Pass

/-!
# Uniform prices for the lists on the short pairs
-/

namespace Voronoi.Inset

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
{I : Finset (Finset S.label)}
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
variable {name : Finset S.label → ℕ}
open Pointer Beacon
open Glint
variable {c₀ : Compass.Settings p}
variable {κ : Type} {key : Finset S.label → κ}

theorem short (b : Agreement.Bound (depth₀+1) p.angles.labels) :
    ∃ u, Agreement.Bound depth₀ u ∧
      ∀ {S : Sample R3 χ} {f : Model S p} {s : Scene f} {I : Finset (Finset S.label)}
        {zone K₀ n} {key : Finset S.label → Key s}, Listed s I zone K₀ n →
        Book s I key K₀ → Condense.Prepared f I (row f key) (K₀*u (levels S.n)) := by
  obtain ⟨u,g,a⟩ := (paid p b).and (Needle.prices_at (χ:=χ) depth₀)
  refine ⟨_,(Agreement.Bound.const 8).mul (Once.short g),?_⟩
  intro S f s I zone K₀ n key c r
  obtain ⟨z,t⟩ := a (levels S.n) _ le_rfl
  exact r.prepared c z rfl t

theorem enlarge {k : Finset S.label → κ} (c : Condense.Prepared f I k m) (l : m ≤ n) :
    Condense.Prepared f I k n := by
  obtain ⟨J,j,a,w⟩ := c
  exact ⟨J,j,a.trans l,w⟩

end
end Voronoi.Inset
