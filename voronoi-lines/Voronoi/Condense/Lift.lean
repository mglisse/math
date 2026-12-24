import Voronoi.Condense.Charge
import Voronoi.Glint.Pressure

/-!
# Use existing leaves for point estimates
-/

namespace Voronoi.Condense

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
variable {h L₀ K₀ : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}
open Pointer Beacon
open Glint
variable {k₁ : Finset S.label → Finset S.label} {t₁' : Finset S.label → R3}

theorem low (s : Scene f) (mi : i ∈ S.M) (mk : k ∈ S.M)
    (y : dist (f.pos k) (f.pos i) ≤ 3*S.d i) : s.coarse i < s.leaf k := by
  apply lt_of_le_not_ge (link s mi mk y)
  intro w
  have g : (s.coarse i).height ≤ 0 := Node.higher w
  have h := Ramp.strict (s:=s) (Glint.short s mi)
  omega

theorem leaf (s : Scene f) (mi : i ∈ S.M) (mj : j ∈ S.M)
    (a : s.leaf k ≤ s.leaf i) (b : s.leaf k ≤ s.leaf j) :
    f.pos i = f.pos j := by
  have h : s.leaf k = s.leaf i := Node.ancestors a le_rfl rfl
  have g : s.leaf k = s.leaf j := Node.ancestors b le_rfl rfl
  rw [← s.center mi,←s.center mj,←h,←g]

structure Points (f : Model S p) (I : Finset (Finset S.label))
    (k : Finset S.label → Finset S.label) : Prop where
  mem : I ⊆ S.M
  used : ∀ i ∈ I, k i ∈ S.M
  near : ∀ i ∈ I, dist (f.pos (k i)) (f.pos i) ≤ 3*S.d i

def Separated (s : Scene f) (I : Finset (Finset S.label)) (e : Bool) :=
  ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → f.R.long e i = f.R.long e j → s.coarse i = s.coarse j →
    i ≠ j → color s e i = color s e j ∧ Apart f i j

end
end Voronoi.Condense
