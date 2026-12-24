import Voronoi.Ledge.Push
import Voronoi.Hinge.Choose

/-!
# Putting scalar rows in the common test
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

theorem first (g₀ : Brace.Tools p) (d : Slabs.Rows s I b ε K₀ n m 120 q₂ S₀)
    (t : Trial (rows s I .middle b q₂) none E₀ M names L₁ ref r₀)
    (sub : V₀ ⊆ E₀) (y : V₀.Nonempty) (o : Hinge.Reserve t₁₀)
    (x : Hinge.Chart f .middle b V₀ L₁ (r₀ ∘ t₁₀) c) (l : 4 ≤ l₀) :
    Source (scalar f b c ε S₀) V₀ L₁ (r₀ ∘ t₁₀) M := by
  obtain ⟨u,v,r,p⟩ := o
  have a : Tines.Rows f E₀ L₁ r₀ q₂ M := Tines.rows_of t
  have h := Reeds.view d (a.sub sub t₁₀) x y (u:=⟨0,by omega⟩) (v:=⟨1,by omega⟩)
    (w:=⟨2,by omega⟩) (by exact Nat.zero_lt_succ _) (by exact Nat.lt_succ_self 1)
  refine ⟨First.shared d h l,?_,?_,?_⟩
  · intro i j o A m
    exact First.entry d g₀ (r₀ (t₁₀ j) A).property (h.good o m) (x.width false j _ m)
  · intro i j _ A m C n e eq k
    exact First.push d t (sub m) (sub n) (p j) r eq (t₁₀ k)
  intro i j k o _ A m C n e eq
  exact Or.inl (Clasp.scalar d.toClock (r₀ (t₁₀ i) C).property (r₀ (t₁₀ j) A).property
    (h.rows.incident n m eq.symm i j) (h.ordered o n m).le
    (First.upper d (r₀ (t₁₀ j) A).property))

end
end Voronoi.Ledge
