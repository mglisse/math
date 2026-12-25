import Voronoi.LedgeRows.Source
import Voronoi.Ledge.Team

/-!
# The earlier pole fixes the sign independently of the local frame
-/

namespace Voronoi.FocalRows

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


variable {c' : Frame R3}

/-- The two marked events on one edge in the angular order. -/
structure Valid (f : Model S p) (b c : Frame R3) (i j : Finset S.label) : Prop where
  fixed : Pitch.Fixed f i (ang f c i)
  caps : Stations.Caps S b
  mem : j ∈ S.M
  pair : f.R.atEnd false i = f.R.atEnd false j
  gap : 100*Kite.angle f false c j ≤ ang f c i

theorem Valid.sign (x : Valid f b c i j) (y : Valid f b c' i j) :
    Clasp.sign f b c i = Clasp.sign f b c' i := by
  have t := Steering.measure (cap f x.fixed.mem false x.caps) (later_cap x.mem x.pair x.caps)
  rw [later_pole,later_turn] at t
  change 99*delta f false i j ≤ 100*|Pointer.step f false b i j| at t
  have n : Pointer.step f false b i j ≠ 0 := by
    intro he
    rw [he,abs_zero] at t
    linarith only [t,(Clasp.turn x.fixed.good x.gap).1,x.fixed.pos]
  have u := Clasp.way x.fixed.good x.gap x.caps x.mem x.pair
  have v := Clasp.way y.fixed.good y.gap y.caps y.mem y.pair
  rcases Arena.signs (Clasp.unit f b c i) with h|h <;>
    rcases Arena.signs (Clasp.unit f b c' i) with l|l <;>
    rw [h] at u ⊢ <;> rw [l] at v ⊢
  all_goals exact (n (by linarith only [u,v])).elim

end
end Voronoi.FocalRows
