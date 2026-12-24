import Voronoi.Ledge.Spare

/-!
# Keeping all interior comparisons
-/

namespace Voronoi.Ledge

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
variable {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ}

variable {ι : Type} {M : ℕ} {E₀ : Finset (ι × ι)} {L₁ : ι → S.label} {name : ι × ι → β₁}
variable {ref : ι → I} {r₀ : Fin h → ι × ι → I} {V₀ : Finset (ι × ι)} {u v : Fin h}
variable {a₀ c₀ : ι × ι} {o₀ : Suffix.Role}
variable {w : Fin h} {l₁ l₂ : Fin h → ℝ}
open Rail Timeline
variable {y₁ : Tripod.Picks l₀ h} {u₁ v₁ : Fin l₀}

open Endpoint

variable {z : Setup f} {t₀ : Fin l₀ ↪o Fin h} {v₂ v₃ : Fin h}

theorem Source.trim (t : Source z E₀ L₁ r₀ M) (l : l₀+3 ≤ h) :
    ∃ r : Fin l₀ → ι × ι → I, Table z E₀ L₁ r M := by
  let k : Fin l₀ → Fin h := fun i => ⟨i.val+2,by omega⟩
  have x : StrictMono k := by
    intro i j y
    simp only [k,Fin.lt_def] at *
    omega
  refine ⟨_,t.keep (t₀:=⟨⟨k,x.injective⟩,x.le_iff_le⟩) (u:=⟨0,by omega⟩) (v:=⟨1,by omega⟩)
    (w:=⟨l₀+2,by omega⟩) (by exact Nat.zero_lt_succ _) ?_ ?_⟩
  · intro i
    change 1 < i.val+2
    omega
  intro i
  change i.val+2 < l₀+2
  omega

theorem Shared.gap (t : Shared z E₀ L₁ r₀ M) (l : u < v)
    (p : a₀ ∈ E₀) (q : c₀ ∈ E₀) :
    10^9*ang f z.c (r₀ u a₀).val ≤ ang f z.c (r₀ v c₀).val :=
  Pitch.gap t.panel.toTable l p q

theorem Shared.sign (t : Shared z E₀ L₁ r₀ M) (e : Bool) : |z.sense e| = 1 :=
  Pointer.unit t.unit e

end
end Voronoi.Ledge
