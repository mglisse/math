import Voronoi.Ledge.Rows

/-!
# Two spare steps and one initial observation suffice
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

namespace Source
variable (t : Source z E₀ L₁ r₀ M)
include t

theorem spare (l : u < v) (r : u < w)
    (p : a₀ ∈ E₀) (q : c₀ ∈ E₀) (g : side e a₀ = side e c₀) (j : Fin h)
    (d : z.Direct e (r₀ w c₀).val (r₀ v a₀).val) :
    z.Connect e (r₀ v a₀).val (r₀ j c₀).val := by
  have x := t.ready l p
  have y := t.ready r q
  have k := t.push l p q g w
  have a := y.cost
  have b := y.pos
  unfold Setup.Push at k
  rw [t.same q w j] at a b k
  exact Clasp.combine (t.incident p q g v j) (Dial.common (t.row q j w) e)
    (Pointer.unit t.unit e) x.good.cost b x.pos x.cost a (t.push l p q g j) k
    (t.push r q p g.symm v) (t.move q j w e) d

theorem inside (l : u < v) (r : v < w) (a : w < v₂)
    (p : a₀ ∈ E₀) (q : c₀ ∈ E₀) (g : side e a₀ = side e c₀) (j : Fin h) :
    z.Connect e (r₀ w a₀).val (r₀ j c₀).val := by
  rcases t.direct r a p q g with h|h
  · exact t.spare (l.trans r) l p q g j h
  exact t.spare (l.trans r) ((l.trans r).trans a) p q g j h

theorem keep (l : u < v) (a : ∀ i, v < t₀ i) (d : ∀ i, t₀ i < w) :
    Table z E₀ L₁ (r₀ ∘ t₀) M :=
  ⟨t.toShared.sub Subset.rfl t₀,fun i _ p => t.ready (a i) p,
   fun _ p _ q _ g i _ => t.inside l (a i) (d i) p q g _⟩

end Source

end
end Voronoi.Ledge
