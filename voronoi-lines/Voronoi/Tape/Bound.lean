import Voronoi.Tape.Price

/-!
# An upper bound directly on the selected set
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

namespace Plan
variable (a : Plan s I β₁)

def Test (o : Suffix.Role) (b C : ℕ) :=
  a.board.Test a.clock o b Joint.copies C

theorem count (sub : I ⊆ S.M) (eq : levels S.n = h) (m : a.Small K₀)
    (w : a.board.Cases a.clock (color S I) b₁ C₁ n) (r : ℕ) :
    I.card ≤ K₀ * price b₁ r h C₁ n := by
  rcases I.eq_empty_or_nonempty with z|⟨i,mi⟩
  · rw [z,card_empty]
    exact Nat.zero_le _
  letI : Nonempty ↥I := ⟨⟨i,mi⟩⟩
  letI : LinearOrder ↥I :=
    LinearOrder.lift' (Fintype.equivFin ↥I) (Fintype.equivFin ↥I).injective
  have g := a.board.upper (valid (f.roles.valid.sub sub)) w (a.limited m)
    (vertices s sub eq) (marks sub eq) r
  rwa [Fintype.card_coe,mul_comm] at g

end Plan

end
end Voronoi.Tape
