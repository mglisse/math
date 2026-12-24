import Voronoi.Encounter.Turn

/-!
# Intersecting intervals on a long row have the same band
-/

namespace Voronoi.Encounter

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
variable {q : Finset S.label → ℤ}
open Voyage

theorem middle (c : Notches.Family s I b ε K₀ n m)
    (mi : i ∈ I) (mj : j ∈ I) (mk : k ∈ I)
    (r : f.R.long e i = f.R.long e j) (v : s.coarse i = s.coarse j)
    (q : f.R.short i = f.R.short k) (u : Notches.tick f i = Notches.tick f k)
    (l : stamp f .middle b i ≤ stamp f .middle b j)
    (y : stamp f .middle b j ≤ stamp f .middle b k) :
    Guard.band S i = Guard.band S j := by
  have t := turn c mi mj mk r q u l y
  have z := c.band_eq mi mk q u
  have a : Return s e i j k := ⟨t,v,c.mem mk,z,Dial.common q e,
    (c.clear mi mk q u).near (Dial.same (c.mem mk) (c.mem mi) z.symm) e⟩
  exact a.same (Pointer.unit c.aim.sign e)
    (middle_short c.toClock mi mj t.left l a.first)
    (middle_short c.toClock mj mk a.next y a.second)

theorem overlap (c : Notches.Family s I b ε K₀ n m) :
    (rows s I .middle b (Notches.tick f)).Overlap := by
  intro e i mi j mj k mk r a w y
  obtain ⟨t,v⟩ := Scalar.long.mp r
  obtain ⟨q,u⟩ := Scalar.short.mp a
  exact middle c mi mj mk t v q u ((Scalar.ordered mi mj).mp w) ((Scalar.ordered mj mk).mp y)

end
end Voronoi.Encounter
