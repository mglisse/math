import Voronoi.Ledge.Arrival

/-!
# Transporting the angular reading to the incident row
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

namespace Second
variable (t : Brace.Base s I g U₀ rep b ε E₀ L₁ r₀ M y₁ c)
include t

theorem push (l : u₁ < v₁) (a : a₀ ∈ E₀) (d : c₀ ∈ E₀) (y : side e a₀ = side e c₀)
    (j : Fin l₀) :
    (angular s b c ε rep).Push e (t.obs v₁ a₀).val (t.obs j c₀).val := by
  let w := t.step v₁ a₀
  let z := t.step j c₀
  have x := entry t l a
  have h := (t.obs v₁ a₀).property
  have m := (r₀ y₁.cut a₀).property
  have r := t.rows.fixed a w y₁.cut
  have bound : Merger.scale s (rep (t.obs v₁ a₀).val) ≤ S.d (r₀ y₁.cut a₀).val := by
    change Merger.scale s (rep (r₀ w a₀).val) ≤ _
    rw [r]
    linarith only [t.data.limit m,S.positive_d _ (t.team.mem m)]
  have k := Clasp.strong t.team.toData t.team.aim h
    (Dial.common (t.rows.row a w y₁.cut) e) t.team.travel (t.valid v₁ a).fixed
    x.cost (motion t.data h m r e) x.pos bound (fun _ g => arrival t v₁ a g)
    (Rail.room t.trial y₁.next a d e y rfl)
  exact Clasp.move (t.rows.incident a d y w y₁.last)
    (Dial.common (t.rows.row d z y₁.last) e) (Pointer.unit t.team.aim.sign e)
    (motion t.data (t.obs j c₀).property (r₀ y₁.last c₀).property
      (t.rows.fixed d z y₁.last) e) k

end Second

end
end Voronoi.Ledge
