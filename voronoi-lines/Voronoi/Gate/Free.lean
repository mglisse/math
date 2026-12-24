import Voronoi.Gate.Price

/-!
# An uncovered set of observations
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

structure Entrance (p : Plot.Parameters χ) (F h n : ℕ) : Prop where
  start : Ramp.Launch p F h n
  wide : Compass.WideTest p F h n
  seen : Slide.Paid p h n
  gain : Gain.Paid p h n
  prices : Needle.Available (χ:=χ) h n
  positive : 1 ≤ n
  enough : F ≤ n

theorem free (z : Task p h n m) (t : Entrance p F h n) (eq : levels S.n = h)
    (tree : Branches.Tree s.Cell F) (o : Branches.Walks w w') (u : Shelter.Clean f)
    {A : Bool → Finset S.label → s.Cell}
    (v : Depot.Stock S.M f.R w s.coarse s.bottom A h K₀ n)
    (start : Lanes.File S.M s.fine s.bottom f.R.short w w' K₀ n) :
    S.M.card ≤ K₀*fine n m := by
  letI : Nonempty s.Cell := ⟨s.net.leaf 0⟩
  have a := t.prices eq f.roles f.measured
  have top (i) (mi : i ∈ S.M) : s.wide i ≤ s.coarse i := by
    obtain ⟨_,_,_,_,_,r,g,l⟩ := s.chain mi
    exact (l.trans g).trans r
  have hi (i) (mi : i ∈ S.M) : s.coarse i ≤ s.fine i := by
    obtain ⟨_,_,r,g,l,_⟩ := s.chain mi
    exact (l.trans g).trans r
  have lo (i) (mi : i ∈ S.M) : s.fine i ≤ s.bottom i := (s.chain mi).2.1
  obtain ⟨J,j,b,y⟩ := Fine.obtain_fine tree o f.roles.valid v start top hi lo
    v.below lo (Shelter.stretch s) (t.wide s eq o u) (t.seen s eq o)
    a.band (s.localTravel a).1
  exact (b.trans (Nat.add_le_add_left (joined z t.gain eq o.left a u t.positive j y) _)).trans_eq
    (by unfold fine; ring)

end
end Voronoi.Gate
