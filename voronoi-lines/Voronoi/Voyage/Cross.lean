import Voronoi.Voyage.Cut

/-!
# Propagation along the actual suffix components
-/

namespace Voronoi.Voyage

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
variable {w w' : s.Cell → ℕ} {F n₁ n₂ D₁ D₂ : ℕ}
variable {B₀ : Stations.Data S.label} {π : ℕ → ℕ} {M₀ D₃ : ℕ}
variable {q₁ : Finset S.label → s.Cell} {d₁ : Finset S.label → ℝ}
variable {V : Motion χ}
open Plot.Model
local notation "D₀[" i "]" => Model.diam (S:=S) i
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}
open Dial
open Batch Propagation
variable {b : Frame R3} {zone : Zone} {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ}
variable {h L₀ K₀ : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
open Pointer
variable {big : Bool} {N₁ R₁ : ℤ}
variable {β₁ : Type} {a₁ : Tape.Plan s I β₁} {x₀ y₀ z₀ : I} {hard : Prop}
variable {d₀ : Finset S.label → ℝ}

/-- Only links inside the reachable component have to meet the size test. -/
theorem follow (sub : I ⊆ S.M) (mi : i ∈ S.M) (m : Room a₁ e x₀ y₀)
    (w : ∀ ⦃k l⦄, Room a₁ e x₀ k → Room a₁ e x₀ l → a₁.board.near e k l →
      Paid s e k.val l.val (d₀ l.val))
    (v : ∀ ⦃k⦄, Room a₁ e x₀ k → Pointer.Test f e mi k.val K ε hard (d₀ k.val))
    (r : allowance f i K + dist (point f e x₀.val) (point f e i) ≤ d₀ x₀.val) :
    Held f e i y₀.val ε (allowance f i K) hard := by
  let d (k : I) := d₀ k.val
  let q (k : I) := point f e k.val
  let p (k : I) := f.pos k.val
  have t := v (k:=x₀) .refl
  obtain ⟨_,_,_,_,_,c,u,_⟩ := t
  have z : Passage (step a₁ e x₀) s.net p q d (ball f e mi) (site f (!e) i)
      (allowance f i K) ε hard :=
    ⟨c.length,u.sign,fun k => s.member (sub k.property),
      fun _ _ h => w h.1 h.2.1 h.2.2,fun _ _ h => v h.2.1⟩
  exact z.bound (Room.steps m) (v .refl) r

end
end Voronoi.Voyage
