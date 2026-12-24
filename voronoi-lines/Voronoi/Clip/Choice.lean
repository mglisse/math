import Voronoi.Clip.Pivot

/-!
# Choosing a least scale before choosing a side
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

theorem concrete [d : DecidableEq β₁]
    (z : ∀ V ⊆ E₀, Tines.Same L₁ V → (V.image fun A => q (r₀ u A).val).card ≤ n) :
    Tines.Uses L₁ r₀ q u n E₀ := by
  have b : d = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim ..
  subst d
  exact z

namespace Table
variable (t : Table s I g U₀ rep E₀ L₁ r₀ M c)
include t

theorem choices (l : u < v₁) (o : v₁ < v₂) (r : v₂ < v₃) :
    Tines.Uses L₁ r₀ rep v₁ cost E₀ := by
  apply concrete
  intro V sub z
  rcases V.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨A,p,low⟩ := exists_min_image V (size s rep r₀ v₁) h
  by_cases y : Flank.Left f false c (r₀ v₁ A).val
  · apply t.price sub z p low (o.trans r) ((l.trans o).trans r)
    exact fun _ a => ⟨fun _ => t.gap l (sub a) (sub p),fun g => (g y).elim⟩
  apply t.price sub z p low (o.trans r) r
  exact fun _ a => ⟨fun g => (y g).elim,fun _ => t.gap o (sub p) (sub a)⟩

end Table

end
end Voronoi.Clip
