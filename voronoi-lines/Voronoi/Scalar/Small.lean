import Voronoi.Scalar.Aligned

/-!
# The scalar interval of a small reading ends early
-/

namespace Voronoi.Scalar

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
variable {name : Finset S.label → ℕ}
open Pointer
variable {big : Bool} {N₁ R₁ : ℤ}

namespace Clock
variable (c : Clock s I .low b ε K₀ n)
include c

theorem shift (mi : i ∈ I) (mj : j ∈ I) (r : f.R.short i = f.R.short j) (e) :
    |step f e b i j| ≤ 2*(width f .low i+width f .low j) :=
  (step_bound ..).trans (short_low (c.mem mi) (c.mem mj) r (c.here _ mi) (c.here _ mj) e)

theorem early (mi : i ∈ I) (mj : j ∈ I) (r : f.R.short i = f.R.short j) :
    stamp f .low b j ≤ stamp f .low b i + 10^7*width f .low i := by
  have t := (abs_le.mp (c.shift mi mj r false)).2
  unfold step at t
  linarith only [t,(buffer f c.scalar b (c.mem mi) false).2,
    (buffer f c.scalar b (c.mem mj) false).1,width_pos f (c.mem mi) .low,width_pos f (c.mem mj) .low]

theorem low_overlap (mi : i ∈ I) (mj : j ∈ I) (mk : k ∈ I)
    (r : f.R.long e i = f.R.long e j) (v : s.coarse i = s.coarse j)
    (q : f.R.short i = f.R.short k)
    (l : stamp f .low b i ≤ stamp f .low b j) (u : stamp f .low b j ≤ stamp f .low b k) :
    Guard.band S i = Guard.band S j := by
  apply c.single mi mj r v
  by_contra x
  linarith only [c.early mi mk q,u,c.gap mi mj r v (lt_of_le_of_ne l x),
    le_max_left (width f .low i) (width f .low j),width_pos f (c.mem mi) .low]

end Clock

end
end Voronoi.Scalar
