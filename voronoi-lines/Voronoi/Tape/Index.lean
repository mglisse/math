import Voronoi.Suffix.Upper
import Voronoi.Batch.Leaves

/-!
# Moving a clock on the marks to an integer rank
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

section

variable {α : Type} {L : Finset α} {x y : α} {time : α → τ} [LinearOrder τ]

def rank (L : Finset α) (time : α → τ) (x : α) := Timeline.index (L.image time) (time x)

theorem rank_lt (a : x ∈ L) (b : y ∈ L) :
    rank L time x < rank L time y ↔ time x < time y :=
  (Timeline.index_strict _).lt_iff_lt (mem_image_of_mem time a) (mem_image_of_mem time b)

theorem rank_le (a : x ∈ L) (b : y ∈ L) :
    rank L time x ≤ rank L time y ↔ time x ≤ time y := by
  rw [←not_lt,rank_lt b a,not_lt]

theorem rank_eq (a : x ∈ L) (b : y ∈ L) :
    rank L time x = rank L time y ↔ time x = time y := by
  rw [le_antisymm_iff,rank_le a b,rank_le b a,le_antisymm_iff]

end

/-- All the geometrically defined functions can be kept on the
original marks when passing to subsets. -/
structure Plan (s : Scene f) (I : Finset (Finset S.label)) (β : Type) where
  name : Suffix.Role → Finset S.label → β
  scalar : Bool
  time : Finset S.label → ℕ
  know : ∀ ⦃o i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → name o i = name o j → f.R.pair o i = f.R.pair o j
  coarse : ∀ ⦃e i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → name (some e) i = name (some e) j →
    s.coarse i = s.coarse j

end
end Voronoi.Tape
