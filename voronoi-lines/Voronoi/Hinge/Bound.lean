import Voronoi.Hinge.Costs
import Voronoi.Slabs.Listed

/-!
# The scalar test on the two long roles
-/

namespace Voronoi.Hinge

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {θ τ ε δ σ A B C D T K R ρ κ η J L : ℝ}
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
open Dial Batch Pointer Scalar
variable {b c : Frame R3} {zone : Zone} {h L₀ K₀ : ℕ}
variable {β₁ : Type} {q : Finset S.label → β₁} {a₁ : Tape.Plan s I β₁} {x₀ y₀ z₀ : I}
variable {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ} {hard : Prop}

variable {ι : Type} {M : ℕ} {E₀ : Finset (ι × ι)} {L₁ : ι → S.label} {name : ι × ι → β₁}
variable {ref : ι → I} {r₀ : Fin h → ι × ι → I} {V₀ : Finset (ι × ι)} {u v : Fin h}
variable {a₀ c₀ : ι × ι} {o₀ : Suffix.Role}
variable {w : Fin h} {l₁ l₂ : Fin h → ℝ}
open Rail Timeline
variable {names : ι × ι → Tape.Row s β₁ Unit}
variable {t : Fin m → Fin h} {y₁ : ℝ} {a : Annuli m K}
variable {u₁ v₁ : Fin h} {H₀ B₀ : ℕ} {S₀ : Finset S.label → ℝ}
open Departure
variable {d' : Annuli m space}

def boxesCount := (Spatial.packing R3 (1+1)).choose

theorem packing : Spatial.Packing R3 (1+1) boxesCount := (Spatial.packing R3 _).choose_spec

def length (χ : Option ℕ) := steps (Kite.length χ)
def rate (χ : Option ℕ) := cost boxesCount (Kite.cost χ Joint.copies (Kite.length χ))

theorem test (g₀ : Tripod.Tools p) (l : length χ ≤ h) (z : rate χ ≤ B₀)
    (d : Slabs.Hub s I zone b ε K₀ n q) (e : Bool) :
    (rows s I zone b q).Test (some e) h B₀ := by
  intro ι _ E₀ names L₁ ref r₀ t
  have y := cheap g₀ packing d t l
  exact fun v => (y v).trans (Nat.mul_le_mul_right _ z)

theorem scalar (g₀ : Tripod.Tools p) (l : length χ ≤ h) (z : rate χ ≤ B₀) (n₀ : ℕ) :
    Slabs.LongTest p n₀ h B₀ := by
  intro S f s I zone b ε K₀ n β₁ q _ d
  exact test g₀ l z d

end
end Voronoi.Hinge
