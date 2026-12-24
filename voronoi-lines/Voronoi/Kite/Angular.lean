import Voronoi.Kite.Flight

/-!
# The common price of a panel in either order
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

variable [Fintype ι]

theorem angular_bound (d : Batch.Data f I .stable n) (y : Setting f I .stable b ε)
    (j' : Screen s I e E₀ L₁ name M r₀ c (orient ε e))
    (t : ∀ i, ∀ a ∈ E₀, angles f e c r₀ i a ≤ 10^60*theta f (r₀ i a).val)
    (z : length χ ≤ h) : Cheap E₀ (cost χ M h) := by
  apply Vane.select j'.panel (show 2*Vista.length χ < h from z)
  intro V k _ l b₀ l₁ l₂ r
  have v := j'.sub k l
  exact v.finish b₀ r (angular d y v b₀ r (fun _ _ m => t _ _ (k m))) (Nat.le_succ _)

theorem scalar_bound (d : Clock s I zone b ε K₀ n)
    (j' : Screen s I e E₀ L₁ name M r₀ c (orient ε e))
    (t : Flight f zone b E₀ r₀) (z : length χ ≤ h) : Cheap E₀ (cost χ M h) := by
  have w := scalar d j' t
  apply Vane.select j'.panel (show 2*Vista.length χ < h from z)
  intro V k _ l b₀ l₁ l₂ r
  exact (j'.sub k l).finish b₀ r (w.sub k l) (Nat.le_succ _)

end
end Voronoi.Kite
