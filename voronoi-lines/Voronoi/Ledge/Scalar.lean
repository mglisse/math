import Voronoi.Ledge.Trim

/-!
# Readings in the scalar order
-/

namespace Voronoi.Ledge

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

def scalar (f : Model S p) (b c : Frame R3) (ε : ℝ) (S₀ : Finset S.label → ℝ) :
    Setup f := ⟨b,c,ε,S₀,f.sigma,fun _ => 1⟩

namespace First
variable (d : Slabs.Rows s I b ε K₀ n m 120 q₂ S₀)
include d

theorem upper (mi : i ∈ I) : S₀ i ≤ S.d i := by
  linarith only [d.size.small i mi,d.positive mi]

theorem entry (g₀ : Brace.Tools p) (mi : i ∈ I)
    (x : Good f i (ang f c i) (f.sigma i)) (y : Pointer.width f .middle i ≤ ang f c i) :
    (scalar f b c ε S₀).Entry i := by
  refine ⟨x,d.positive mi,?_,?_,Brace.scalar s g₀ (d.mem mi) (upper d mi) y,
    d.aim.reads (by decide) _ mi,ends (d.mem mi)
      (scalar_ends (d.mem mi) (d.here _ mi) d.aim.caps)⟩
  · change f.len i ≤ 16*S₀ i
    linarith only [d.length mi,d.positive mi]
  change basic f i ≤ 10^9*S₀ i
  linarith only [d.size.cost i mi,d.positive mi]

theorem shared (t : Reeds.View s I b ε K₀ n m q₂ S₀ E₀ L₁ r₀ M c)
    (r : 4 ≤ h) :
    Shared (scalar f b c ε S₀) E₀ L₁ r₀ M := by
  refine ⟨t.rows.toLines,d.aim.caps,d.aim.sign,
    t.rows.panel d.mem (t.chart.table false) (t.chart.tilt false),t.count r,?_,?_⟩
  · exact fun _ p u v => d.scale (r₀ u _).property (r₀ v _).property (t.rows.row p u v)
      (t.rows.fixed p u v)
  intro A p u v e
  have x := d.station (r₀ u A).property (r₀ v A).property (t.rows.row p u v) (t.rows.fixed p u v) e
  rw [dist_comm]
  change _ ≤ 40*S₀ (r₀ u A).val
  linarith only [x,d.positive (r₀ u A).property]

end First

end
end Voronoi.Ledge
