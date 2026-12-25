import Voronoi.ScalarRows.Long

/-!
# Counting both stages in the middle case
-/

namespace Voronoi.ScalarRows

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder Ledge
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
open Departure Pitch Iris
variable {rep : Finset S.label → Finset S.label} {U₀ : Finset S.label → g.Cell}
variable {Q₁ : Finset S.label → R3} {a : Bool → Finset S.label → Tag g}
variable {β₁ : Type} {q : Finset S.label → β₁} {a₁ : Tape.Plan s I β₁} {x₀ y₀ z₀ : I}
variable {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ}

variable {ι : Type} {M : ℕ} {E₀ : Finset (ι × ι)} {L₁ : ι → S.label} {name : ι × ι → β₁}
variable {ref : ι → I} {r₀ : Fin h → ι × ι → I} {V₀ : Finset (ι × ι)} {u v : Fin h}
variable {a₀ c₀ : ι × ι} {o₀ : Suffix.Role}
variable {w : Fin h} {l₁ l₂ : Fin h → ℝ}
open Rail Timeline
variable {y₁ : Tripod.Picks l₀ h} {u₁ v₁ : Fin l₀}

open Endpoint

variable {z : Setup f} {t₀ : Fin l₀ ↪o Fin h} {v₂ v₃ : Fin h}
variable {q₂ : Finset S.label → ℕ} {S₀ : Finset S.label → ℝ}
variable {names : ι × ι → Tape.Row s ℕ Unit} {t₁₀ : Fin l₀ → Fin h}
variable {B₀ C₀ : ℕ}
variable {strong : Bool}


def fee (χ : Option ℕ) (k h n : ℕ) := TapeRows.price (rounds χ k) h (price χ k) n

theorem count (g₀ : Brace.Tools p) (y : Aperture.Excludes χ k₀)
    (c : Notches.Family s I b ε K₀ n m) (eq : levels S.n = h) :
    I.card ≤ K₀*((1+fee χ k₀ h n*Slabs.loss 120)*fee χ k₀ h n) := by
  obtain ⟨J,j,a,l⟩ := Notches.choose f I
  simpa only [mul_one] using TapeRows.pair c.mem eq c.band j (first g₀ y (c.sub j) a)
    (Sight.Select.one (second g₀ c l.le k₀) (le_refl 1))

theorem goal (g₀ : Brace.Tools p) (y : Aperture.Excludes χ k₀) (m h n : ℕ) :
    Goal p .middle h n ((1+fee χ k₀ h n*Slabs.loss 120)*fee χ k₀ h n*
      Notches.colors m*Scalar.colors) := by
  intro S f s eq I K₀ c
  rw [←mul_assoc]
  apply (Scalar.select c (by decide)).pay
  rintro J _ _ ⟨_,_,a⟩
  rw [←mul_assoc]
  apply (Notches.select a m).pay
  intro L _ _ w
  exact count g₀ y w eq

end
end Voronoi.ScalarRows
