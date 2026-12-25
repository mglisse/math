import Voronoi.Brace.Pair

/-!
# Selecting actual observations in reverse chronological order
-/

namespace Voronoi.Brace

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
open Departure Pitch Iris
variable {rep : Finset S.label → Finset S.label} {U₀ : Finset S.label → g.Cell}
variable {Q₁ : Finset S.label → R3} {a : Bool → Finset S.label → Tag g}
variable {β₁ : Type} {q : Finset S.label → β₁} {a₁ : Tape.Plan s I β₁} {x₀ y₀ z₀ : I}
variable {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ} {hard : Prop}

variable {ι : Type} {M : ℕ} {E₀ : Finset (ι × ι)} {L₁ : ι → S.label} {name : ι × ι → β₁}
variable {ref : ι → I} {r₀ : Fin h → ι × ι → I} {V₀ : Finset (ι × ι)} {u v : Fin h}
variable {a₀ c₀ : ι × ι} {o₀ : Suffix.Role}
variable {w : Fin h} {l₁ l₂ : Fin h → ℝ}
open Rail Timeline
variable {y₁ : Tripod.Picks l₀ h} {u₁ v₁ : Fin l₀}

/-- Each selection uses only the three events on this edge. Thus restriction to
a different local graph leaves the observations unchanged. -/
def place (f : Model S p) (r₀ : Fin h → ι × ι → I) (y₁ : Tripod.Picks l₀ h)
    (i : Fin l₀) (A : ι × ι) :=
  if takeRight f (r₀ (y₁.right i) A).val (r₀ y₁.cut A).val then y₁.right i else y₁.left i

def marked (f : Model S p) (r₀ : Fin h → ι × ι → I) (y₁ : Tripod.Picks l₀ h) :=
  Kite.pick r₀ (place f r₀ y₁)

namespace Base
variable (t : Base s I g U₀ rep b ε E₀ L₁ r₀ M y₁ c)
include t

def step (_t : Base s I g U₀ rep b ε E₀ L₁ r₀ M y₁ c) := place f r₀ y₁

def obs := Kite.pick r₀ t.step

theorem spec (i : Fin l₀) (A : ι × ι) :
    y₁.left i ≤ t.step i A ∧ t.step i A ≤ y₁.right i ∧
      (A ∈ E₀ → Draw s rep c (r₀ (y₁.left i) A).val (r₀ (y₁.right i) A).val
        (r₀ (t.step i A) A).val) := by
  unfold step place
  split
  · exact ⟨(y₁.step i).le,le_rfl,fun h => (t.picks i h).1 ‹_›⟩
  exact ⟨le_rfl,(y₁.step i).le,fun h => (t.picks i h).2 ‹_›⟩

theorem exists_step (i : Fin l₀) (A : ι × ι) :
    ∃ j, y₁.left i ≤ j ∧ j ≤ y₁.right i ∧
      (A ∈ E₀ → Draw s rep c (r₀ (y₁.left i) A).val (r₀ (y₁.right i) A).val (r₀ j A).val) :=
  ⟨_,t.spec i A⟩

theorem use (i : Fin l₀) (h : a₀ ∈ E₀) :
    Draw s rep c (r₀ (y₁.left i) a₀).val (r₀ (y₁.right i) a₀).val (t.obs i a₀).val :=
  (t.spec i a₀).2.2 h

theorem before (i : Fin l₀) (A : ι × ι) : t.step i A < y₁.cut :=
  lt_of_le_of_lt (t.spec i A).2.1 (y₁.before i)

theorem behind (l : u₁ < v₁) (A : ι × ι) : y₁.right v₁ < t.step u₁ A :=
  lt_of_lt_of_le (y₁.reverse l) (t.spec _ _).1

theorem valid (i : Fin l₀) (p : a₀ ∈ E₀) : Valid s rep c (t.obs i a₀).val :=
  (t.use i p).valid

end Base

end
end Voronoi.Brace
