import Voronoi.Kite.Table

/-!
# Restriction of the station estimates to any sublist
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

namespace Screen
variable (j' : Screen s I e E₀ L₁ name M r₀ c τ)
include j'

theorem sub (k : V₀ ⊆ E₀) (t : Fin m ↪o Fin h) :
    Screen s I e V₀ L₁ name M (r₀ ∘ t) c τ := by
  refine ⟨⟨j'.mem,?_,?_,?_,?_,?_⟩,j'.unit,j'.panel.sub k t,?_,?_⟩
  · exact fun _ _ z => j'.near _ _ (k z)
  · exact fun _ _ z => j'.far _ _ (k z)
  · exact fun _ _ _ a _ b => j'.cell _ _ _ (k a) _ (k b)
  · exact fun _ _ _ a _ b => j'.label _ _ _ (k a) _ (k b)
  · exact fun u x y => (card_le_card (filter_subset_filter _ k)).trans (j'.price u x y)
  · exact fun _ _ z => j'.room _ _ (k z)
  · exact fun _ _ _ a _ b => j'.toward _ _ _ (k a) _ (k b)

theorem close (u v : Fin h) (p : a₀ ∈ E₀) (q : c₀ ∈ E₀) (y : a₀.1 = c₀.1) :
    dist (S.Q (r₀ u a₀).val (L₁ a₀.1)) (S.Q (r₀ v c₀).val (L₁ a₀.1)) ≤
      90*max (Rim.size s (r₀ u a₀).val) (Rim.size s (r₀ v c₀).val) := by
  have t := j'.toward v u c₀ q a₀ p y.symm
  rw [←y] at t
  exact Rail.close (j'.mem (r₀ u a₀).property) (j'.mem (r₀ v c₀).property) j'.unit
    (j'.toward u v a₀ p c₀ q y) t

theorem entry (f₀ : Frame R3)
    (r : Vane.Ready E₀ f₀ l₁ l₂ (left S L₁) (right S L₁) (poles f e r₀) (angles f e c r₀))
    (u : Fin h) (a : ι × ι) (p : a ∈ E₀) :
    Rim.Entry s e f₀ (Pointer.sense (Rim.sign f e (r₀ u a).val)) (l₁ u) (l₂ u)
      (angles f e c r₀ u a) (r₀ u a).val (L₁ a.1) (L₁ a.2) :=
  ⟨j'.mem (r₀ u a).property,j'.near u a p,j'.far u a p,rfl,(r.pair u a p).1,
    (r.pair u a p).2,by rw [j'.near u a p]; exact r.here u a p,j'.room u a p⟩

end Screen

end
end Voronoi.Kite
