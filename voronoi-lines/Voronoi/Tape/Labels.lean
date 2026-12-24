import Voronoi.Tape.Deck

/-!
# Using only coarse cells and bands that actually occur
-/

namespace Voronoi.Tape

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
open Batch Suffix
variable {zone : Zone} {b₁ C₁ D₂' : ℕ} {β₁ γ₁ τ : Type}
variable {h N L₀ K₀ B k : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}

abbrev Cells (s : Scene f) (I : Finset (Finset S.label)) := ↥(I.image s.coarse)
abbrev Colors (S : Sample R3 χ) (I : Finset (Finset S.label)) := ↥(I.image (Guard.band S))

def color (S : Sample R3 χ) (I : Finset (Finset S.label)) (i : I) : Colors S I :=
  ⟨Guard.band S i.val,mem_image_of_mem _ i.property⟩

theorem color_eq {i j : I} : color S I i = color S I j ↔
    Guard.band S i.val = Guard.band S j.val := Subtype.ext_iff

theorem colors (a : f.R.Local I (Guard.band S) n) :
    (trio f.R I).Local univ (color S I) n :=
  localize a fun _ _ h => color_eq.mp h

namespace Plan
variable (a : Plan s I β₁)

def board : Board I S.label β₁ (Cells s I) where
  trio := trio f.R I
  cell i := ⟨s.coarse i.val,mem_image_of_mem _ i.property⟩
  name o i := a.name o i.val
  scalar := a.scalar
  know := by
    intro o i j h
    rw [pulled,pulled]
    exact a.know i.property j.property h
  coarse := fun _ i j h => Subtype.ext (a.coarse i.property j.property h)

def clock (i : I) := a.time i.val

def Small (K₀ : ℕ) := ∀ o, (I.image (a.name o)).card ≤ K₀

theorem limited (p : a.Small K₀) (o) : (univ.image (a.board.name o)).card ≤ K₀ :=
  (image_le _ _).trans (p o)

theorem atEnd {i j : I} (l : Suffix.Path a.clock (a.board.near e) k i j) :
    f.R.atEnd e i.val = f.R.atEnd e j.val := by
  have z := a.board.present l
  cases e <;> exact z

end Plan

end
end Voronoi.Tape
