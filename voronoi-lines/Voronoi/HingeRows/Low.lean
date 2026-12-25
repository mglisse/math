import Voronoi.HingeRows.Long
import Voronoi.TripleLists.Zones
import Voronoi.TapeRows.Record

/-!
# The low case with one exponential
-/

namespace Voronoi.HingeRows

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder Hinge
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

theorem low (g₀ : Tripod.Tools p) (h n : ℕ) :
    Goal p .low h n (TapeRows.price (length χ) h (rate χ) n * Scalar.colors) := by
  intro S f s eq I K₀ c
  rw [←mul_assoc]
  refine TapeRows.transfer (s:=s) c.mem eq c.band ?_
  apply (Scalar.select c (by decide)).map
  rintro J _ _ ⟨b,ε,a⟩
  exact ⟨_,rows s J .low b (Guard.band S),Tape.paid (a.known rfl) (Tape.no_cost a.long),
    fun _ _ _ _ x => (Scalar.short.mp x).2,.inl ⟨rfl,a.overlap⟩,
    test g₀ le_rfl le_rfl (Slabs.small a)⟩

theorem covers {d : ℕ} {p : Plot.Parameters (some d)} (g₀ : Tripod.Tools p) :
    TripleLists.Covers p .low := by
  intro v t
  exact ⟨_,(TapeRows.rate _ (.const _) t).mul (.const Scalar.colors),fun h => low g₀ h (v h)⟩

end
end Voronoi.HingeRows
