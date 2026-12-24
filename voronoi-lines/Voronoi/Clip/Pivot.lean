import Voronoi.Clip.Travel

/-!
# One side of the pivot controls all active rows at once
-/

namespace Voronoi.Clip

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
open Pitch
variable {rep : Finset S.label → Finset S.label} {U₀ : Finset S.label → g.Cell}
variable {F₀ G₀ : s.Cell}
variable {β₁ : Type} {q : Finset S.label → β₁} {a₁ : Tape.Plan s I β₁} {x₀ y₀ z₀ : I}
variable {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ} {hard : Prop}

variable {ι : Type} {M : ℕ} {E₀ : Finset (ι × ι)} {L₁ : ι → S.label} {name : ι × ι → β₁}
variable {ref : ι → I} {r₀ : Fin h → ι × ι → I} {V₀ : Finset (ι × ι)} {u v : Fin h}
variable {a₀ c₀ : ι × ι} {o₀ : Suffix.Role}
variable {w : Fin h} {l₁ l₂ : Fin h → ℝ}
open Rail Timeline
variable {v₁ v₂ v₃ : Fin h}

namespace Table
variable (t : Table s I g U₀ rep E₀ L₁ r₀ M c)
include t

theorem price (sub : V₀ ⊆ E₀) (h : Tines.Same L₁ V₀) (p : a₀ ∈ V₀)
    (low : ∀ A ∈ V₀, size s rep r₀ u a₀ ≤ size s rep r₀ u A) (l : u < w) (r : v < w)
    (y : ∀ A ∈ V₀, Flank.Chosen f false c (r₀ u a₀).val (r₀ v A).val) :
    (V₀.image fun A => rep (r₀ u A).val).card ≤ cost := by
  have b (A) (q : A ∈ V₀) := t.short (sub p) (sub q) (h p q) l r (y _ q)
  have e : (V₀.image fun A => rep (r₀ u A).val) =
      (V₀.image fun A => rep (r₀ v A).val) :=
    image_congr (fun _ m => t.rows.fixed (sub m) u v)
  rw [e]
  apply Clip.join (r:=fun A => (r₀ v A).val) (Z:=f.pos (r₀ u a₀).val) t.data
    (R:=size s rep r₀ u a₀) (s.fine _).pos (fun _ _ => (r₀ v _).property)
  · exact fun _ a _ d => t.rows.common (sub a) (sub d) (h a d) v v
  · exact fun _ a _ d => t.cross v v _ (sub a) _ (sub d)
  · exact fun _ a => (low _ a).trans_eq (t.radius (sub a) u v)
  · exact fun _ a => (b _ a).1
  exact fun _ a => (b _ a).2

end Table

end
end Voronoi.Clip
