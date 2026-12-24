import Voronoi.Notches.Small

/-!
# One band and a small station change on a middle-range key
-/

namespace Voronoi.Notches

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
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
open Batch Propagation
variable {b : Frame R3} {zone : Zone} {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ}
variable {h L₀ K₀ : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
open Pointer
variable {big : Bool} {N₁ R₁ : ℤ}
open Scalar
variable {q : Finset S.label → ℤ}

namespace Family
variable (c : Family s I b ε K₀ n m)
include c

theorem clear (mi : i ∈ I) (mj : j ∈ I) (a : f.R.short i = f.R.short j)
    (h : tick f i = tick f j) : Close f .middle i j :=
  middle c.toData mi mj a (c.small mi mj a h false)

theorem band_eq (mi : i ∈ I) (mj : j ∈ I) (a : f.R.short i = f.R.short j)
    (h : tick f i = tick f j) : Guard.band S i = Guard.band S j :=
  bands (c.clear mi mj a h) (c.clear mj mi a.symm h.symm)

theorem fixed : (rows s I .middle b (tick f)).Known := by
  intro i mi j mj x
  obtain ⟨a,h⟩ := Scalar.short.mp x
  exact c.band_eq mi mj a h

theorem near : Voyage.Near (rows s I .middle b (tick f)) := by
  intro i mi j mj x
  obtain ⟨a,h⟩ := Scalar.short.mp x
  exact (c.clear mj mi a.symm h.symm).stations (c.band_eq mi mj a h).symm

end Family

end
end Voronoi.Notches
