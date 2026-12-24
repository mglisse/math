import Voronoi.Kite.Span

/-!
# The observation at the larger turn gives the reverse comparison
-/

namespace Voronoi.Kite

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d θ τ ε δ σ A B C D T K R ρ κ η J L : ℝ}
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

theorem angular (d : Batch.Data f I .stable n) (y : Setting f I .stable b ε)
    (j' : Screen s I e E₀ L₁ name M r₀ c (orient ε e))
    (g₀ : Frame R3)
    (r : Vane.Ready E₀ g₀ l₁ l₂ (left S L₁) (right S L₁) (poles f e r₀) (angles f e c r₀))
    (t : ∀ i, ∀ a ∈ E₀, angles f e c r₀ i a ≤ 10^60*theta f (r₀ i a).val) :
    Shift s e E₀ L₁ r₀ := by
  intro u v w _ vw a p z q g
  have i := j'.entry g₀ r v a p
  have k := j'.entry g₀ r w z q
  have m := j'.toward w v z q a p g.symm
  have j := j'.near u z q
  rw [←g] at k m j
  have l := Bearing.gap r.windows vw (Bearing.cone i.aim) (Bearing.cone k.aim)
  exact fun h => reverse_stable d y (r₀ v a).property (r₀ u z).property (r₀ w z).property
    i j k (j'.cell u w z q z q rfl) (by linarith only [l,i.aim.pos]) (t w z q)
    (sense_abs _) h (j'.toward v u a p z q g) (j'.toward v w a p z q g) m

end
end Voronoi.Kite
