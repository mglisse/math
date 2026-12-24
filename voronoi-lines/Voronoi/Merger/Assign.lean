import Voronoi.Merger.Clusters

/-!
# Each initial group pays for at most one short row
-/

namespace Voronoi.Merger

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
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
open Pointer
variable {q : Finset S.label → R3} {A₁ A₂ : g.Cell}
variable {x₀ y₀ z₀ : ↥I} {R₁ : ↥I → ↥I → Prop}
variable {β₁ γ₁ : Type} {row : Finset S.label → β₁} {tag : Finset S.label → γ₁}
open Iris
variable {rep : Finset S.label → Finset S.label}
variable {a : Bool → Finset S.label → Tag g} {r : Finset S.label → β₁}
open Pupil
variable {U₀ : Finset S.label → g.Cell}
variable {key : Finset S.label → Inset.Key s} {t : Finset S.label → Tag g}
variable {b₁ C₁ : ℕ}

def group (s : Scene f) (g : Canopy.Net R3) (key : Finset S.label → Inset.Key s) (t : Finset S.label → Tag g)
    (i : Finset S.label) := (f.R.short i,key i,t i)

theorem assign (x : Iris.Rows s I g key t a K₀ L₀) :
    ∃ U rep, Rows s I g U rep ∧
      (I.image rep).card ≤ (I.image (group s g key t)).card := by
  choose! U y using x.short.below
  have v {i} (mi : i ∈ I) {j} (mj : j ∈ I)
      (z : group s g key t i = group s g key t j) : Admits s g U i j := by
    obtain ⟨eq,h⟩ := Prod.mk.inj z
    obtain ⟨k,w⟩ := Prod.mk.inj h
    exact ⟨eq,x.book.share mi mj k,y _ mi _ mj (Prod.ext eq k) w⟩
  obtain ⟨u,b⟩ := centers I (scale s) (R:=Admits s g U) (fun _ m => v m m rfl)
  exact ⟨U,u,⟨b,x.book.mem⟩,b.paid (group s g key t) (fun _ i _ j => v i j)⟩

end
end Voronoi.Merger
