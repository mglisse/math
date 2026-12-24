import Voronoi.Notches.Large

/-!
# The short key levels increase with time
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

theorem wide (mi : i ∈ I) (mj : j ∈ I) (l : tick f i < tick f j) :
    10^4 * normed f i < normed f j :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right (gap_le m) (np f (c.mem mi)).le)
    (c.sparse mi mj l)

theorem monotone (mi : i ∈ I) (mj : j ∈ I)
    (a : f.R.short i = f.R.short j) (l : stamp f .middle b i ≤ stamp f .middle b j) :
    tick f i ≤ tick f j := by
  by_contra! h
  linarith only [c.wide mj mi h,ordered c.toClock mi mj a l,np f (c.mem mj)]

theorem distinct (mi : i ∈ I) (mj : j ∈ I)
    (a : f.R.short i = f.R.short j) (l : tick f i < tick f j) :
    stamp f .middle b i < stamp f .middle b j :=
  lt_of_not_ge (fun v => l.not_ge (c.monotone mj mi a.symm v))

theorem turns (mi : i ∈ I) (mj : j ∈ I)
    (a : f.R.short i = f.R.short j) (l : tick f i < tick f j) (e) :
    normed f j ≤ 3 * delta f e i j := by
  linarith only [growth (c.mem mi) (c.mem mj) a (c.here _ mj).1 e,c.wide mi mj l,
    np f (c.mem mi)]

end Family

end
end Voronoi.Notches
