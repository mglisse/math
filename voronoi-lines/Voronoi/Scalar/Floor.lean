import Voronoi.Scalar.Compare

/-!
# Rounding a scalar coordinate down with a buffer
-/

namespace Voronoi.Scalar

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
open Batch Propagation
variable {b : Frame R3} {zone : Zone} {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ}
variable {h N L₀ K₀ B k : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}
open Pointer
variable {big : Bool} {N₁ R₁ : ℤ}

def side (w : ℝ) := Ticks.pow16 (Ticks.tick w)
def index (w a : ℝ) := ⌊a / side w⌋
def left (w a : ℝ) := (index w a - (200000:ℝ)) * side w

theorem upper_side (w : ℝ) : w < 16 * side w :=
  (Ticks.upper w).trans_eq (Ticks.succ _)

theorem bracket (q : 0 < d) (τ : ℝ) :
    12500 * d ≤ τ-left d τ ∧ τ-left d τ ≤ 200001 * d := by
  have l : (index d τ : ℝ)*side d ≤ τ :=
    (le_div_iff₀ (show 0 < side d from Ticks.pos _)).mp (Int.floor_le _)
  have u : τ < ((index d τ : ℝ)+1)*side d :=
    (div_lt_iff₀ (show 0 < side d from Ticks.pos _)).mp (Int.lt_floor_add_one _)
  have t : side d ≤ d := Ticks.lower q
  unfold left
  constructor <;> linarith only [upper_side d,l,u,t]

theorem padded (q : 0 < d) (h : |c-τ| ≤ d) :
    10000*d ≤ c-left d τ ∧ c-left d τ ≤ 10^6*d := by
  have w := abs_le.mp h
  constructor <;> linarith only [q,w.1,w.2,(bracket q τ).1,(bracket q τ).2]

end
end Voronoi.Scalar
