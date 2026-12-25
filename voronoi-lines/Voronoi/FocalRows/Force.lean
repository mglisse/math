import Voronoi.FocalRows.Prices

/-!
# One end works in every strong chart on the edge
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

theorem Valid.transfer (x : Valid f b c i j) (y : Valid f b c' i j)
    (u : Pointer.Strong f b e x.fixed.mem (slope f i (ang f c i)) (Clasp.sign f b c i))
    (v : Pitch.Large f i (slope f i (ang f c' i))) :
    Clasp.Force f e b i (slope f i (ang f c' i)) (Clasp.sign f b c' i) := by
  have t := (Pointer.stable y.fixed.mem y.fixed.here y.fixed.low y.fixed.top e).scale
    (Pointer.pair f y.fixed.mem e).tie (Pointer.wd f y.fixed.mem e)
  rw [Pointer.slope_eq] at t
  apply (Clasp.force y.fixed.mem).mpr
  have w : 10^6 * (Pointer.ball f e y.fixed.mem).len (Pointer.site f (!e) i) ≤
      Steering.length (Pointer.ball f e y.fixed.mem) (Pointer.site f (!e) i) (f.width i)
        (slope f i (ang f c' i)) := by
    rw [Pointer.gap,Pointer.measure]
    unfold Pitch.Large at v
    linarith only [v,f.pl y.fixed.mem]
  exact ⟨w,(t.field (Pointer.pair f y.fixed.mem e) w).1,by
    rw [←x.sign y]
    exact u.direction⟩

end
end Voronoi.FocalRows
