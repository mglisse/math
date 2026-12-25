import Voronoi.KiteRows.Path
import Voronoi.LocalFaces.Color

/-!
# Station comparisons on all ordered sublists
-/

namespace Voronoi.KiteRows

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder Kite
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

structure Listed (s : Scene f) (I : Finset (Finset S.label)) (e : Bool)
    (E₀ : Finset (ι × ι)) (L₁ : ι → S.label) (name : ι × ι → β₁)
    (M : ℕ) (r₀ : Fin h → ι × ι → I) (c : Frame R3) (τ : ℝ) : Prop
    extends Screen s I e E₀ L₁ name M r₀ c τ where
  shift : ∀ {m} (t : Fin m ↪o Fin h) (g : Frame R3) (l z : Fin m → ℝ),
    Vane.Ready E₀ g l z (left S L₁) (right S L₁) (poles f e (r₀ ∘ t)) (angles f e c (r₀ ∘ t)) →
      Shift s e E₀ L₁ (r₀ ∘ t)

theorem scalar (d : Clock s I zone b ε K₀ n)
    (a : Screen s I e E₀ L₁ name M r₀ c (orient ε e)) (t : Flight f zone b E₀ r₀) :
    Listed s I e E₀ L₁ name M r₀ c (orient ε e) :=
  ⟨a,fun u _ _ _ _ => (Kite.scalar d a t).sub Subset.rfl u⟩

theorem angular (d : Batch.Data f I .stable n) (y : Setting f I .stable b ε)
    (a : Screen s I e E₀ L₁ name M r₀ c (orient ε e))
    (t : ∀ i, ∀ A ∈ E₀, angles f e c r₀ i A ≤ 10^60*theta f (r₀ i A).val) :
    Listed s I e E₀ L₁ name M r₀ c (orient ε e) :=
  ⟨a,fun u g _ _ r => Kite.angular d y (a.sub Subset.rfl u) g r (fun i => t (u i))⟩

end
end Voronoi.KiteRows
