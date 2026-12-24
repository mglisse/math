import Voronoi.Kite.Scalar

/-!
# Using the first contact of each long pair to measure its turn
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

theorem Table.panel (t : Table s I e E₀ L₁ name M r₀)
    (w : Vane.Table E₀ (angles f e c r₀))
    (l : ∀ i, ∀ a ∈ E₀, ∀ z ∈ E₀,
      Vane.Tilt c (S.L (L₁ z.1)) (angles f e c r₀ i a) ∧
      Vane.Tilt c (S.L (L₁ z.2)) (angles f e c r₀ i a)) :
    Vane.Panel E₀ c (left S L₁) (right S L₁) (poles f e r₀) (angles f e c r₀) := by
  refine ⟨w,?_,?_,fun _ _ _ => rfl,l⟩
  · intro j a _
    have i := t.mem (r₀ j a).property
    exact norm_normal i (f.roles.long i e).left
  intro i a y
  unfold left
  rw [t.near i a y]
  exact normal_orth ..

theorem Table.screen (t : Table s I e E₀ L₁ name M r₀) (p : |τ| = 1)
    (w : Vane.Table E₀ (angles f e c r₀))
    (l : ∀ i, ∀ a ∈ E₀, ∀ z ∈ E₀,
      Vane.Tilt c (S.L (L₁ z.1)) (angles f e c r₀ i a) ∧
      Vane.Tilt c (S.L (L₁ z.2)) (angles f e c r₀ i a))
    (r : ∀ i, ∀ a ∈ E₀, 10^7*Rim.size s (r₀ i a).val ≤
      Departure.accuracy*(S.r (r₀ i a).val*angles f e c r₀ i a))
    (z : ∀ i j, ∀ a ∈ E₀, ∀ c ∈ E₀, a.1 = c.1 →
      Toward s (L₁ a.1) (r₀ i a).val (r₀ j c).val τ) :
    Screen s I e E₀ L₁ name M r₀ c τ :=
  ⟨t,p,t.panel w l,r,z⟩

end
end Voronoi.Kite
