import Voronoi.HingeRows.Rounds
import Voronoi.Hinge.Bound

/-!
# Allowing for three successive changes of the central normal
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

def spacing := 4*Hinge.space

theorem positive : 1 < spacing := by
  unfold spacing
  linarith only [Hinge.positive]

def expand (a : Annuli m spacing) : Annuli m Hinge.space where
  core := 4*a.core
  lo := a.lo
  hi := a.hi
  core_pos := mul_pos (by norm_num) a.core_pos
  lo_pos := a.lo_pos
  valid := a.valid
  near i := by
    have y := a.near i
    unfold spacing at y
    linarith only [y]
  gaps := by
    intro i j l
    apply le_trans _ (a.gaps l)
    exact mul_le_mul_of_nonneg_right
      (by unfold spacing; linarith only [Hinge.positive]) ((a.lo_pos i).le.trans (a.valid _))

theorem enlarge {a : Annuli m spacing} (w : Band f zone b E₀ L₁ r₀ u t a y₁)
    (y : V₀ ⊆ E₀) : Band f zone b V₀ L₁ r₀ u t (expand a) y₁ := by
  have v := w.sub y
  have g : a.core ≤ (expand a).core := by
    change a.core ≤ 4*a.core
    linarith only [a.core_pos]
  exact ⟨v.toRack,fun _ h => (v.core _ h).trans g,fun _ h => (v.start _ h).trans g,
    v.range,v.order,v.diff⟩

end
end Voronoi.HingeRows
