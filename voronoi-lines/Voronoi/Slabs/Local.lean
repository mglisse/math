import Voronoi.Slabs.Rows

/-!
# The same station estimate in all scalar long tests
-/

namespace Voronoi.Slabs

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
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
open Scalar
open Voyage
variable {name : Finset S.label → ℕ} {S₀ : Finset S.label → ℝ}
variable {β₁ : Type} {q : Finset S.label → β₁} {b₁ C₁ H₀ : ℕ}

structure Hub (s : Scene f) (I : Finset (Finset S.label)) (zone : Zone) (b : Frame R3)
    (ε : ℝ) (K₀ n : ℕ) {β₁ : Type} (q : Finset S.label → β₁) : Prop
    extends Clock s I zone b ε K₀ n where
  held : ∀ ⦃i⦄, i ∈ I → ∀ ⦃e⦄ {x y : I}, f.R.long e i = f.R.long e x.val →
    s.coarse i = s.coarse x.val → stamp f zone b i < stamp f zone b x.val →
    Room (rows s I zone b q) e x y → Held f e i y.val (orient ε e) (basic f i) False

theorem small (c : Clock s I .low b ε K₀ n) :
    Hub s I .low b ε K₀ n (Guard.band S) :=
  ⟨c,fun _ mi _ _ _ a v l h => Voyage.small c mi a v l h⟩

theorem middle (c : Clock s I .middle b ε K₀ n) (v : Voyage.Near (rows s I .middle b q)) :
    Hub s I .middle b ε K₀ n q := by
  refine ⟨c,?_⟩
  intro i mi e x y a t l h
  have k : basic f i ≤ (s.coarse x.val).radius := by
    rw [←t]
    linarith only [Voyage.cheap c mi,s.scale (c.mem mi),S.positive_d _ (c.mem mi)]
  exact Voyage.middle c mi (congrArg Prod.fst a) v (o:=some e)
    (Scalar.long.mpr ⟨a,t⟩) k l.le (fun h => h.elim) h

end
end Voronoi.Slabs
