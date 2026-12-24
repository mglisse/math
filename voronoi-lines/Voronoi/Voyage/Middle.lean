import Voronoi.Voyage.Passage

/-!
# The reading at a later mark pays for its whole coarse cell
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

open Scalar

theorem middle_capacity (c : Clock s I .middle b ε K₀ n) (mi : i ∈ I) (mj : j ∈ I)
    (a : f.R.atEnd e i = f.R.atEnd e j) (l : stamp f .middle b i ≤ stamp f .middle b j) :
    10^21 * (s.coarse j).radius ≤ distance f e i j := by
  have t := span_radius s (c.mem mj) c.scalar
  rw [Pointer.width,mul_div_cancel₀ _ (S.positive_r _ (c.mem mj)).ne'] at t
  linarith only [t,middle_room (c.mem mi) (c.mem mj) a (c.here _ mi) (c.window mi)
    (c.window mj) l,(s.coarse j).pos]

theorem forward (c : Clock s I .middle b ε K₀ n) (mi : i ∈ I) (mj : j ∈ I)
    (l : stamp f .middle b i + normed f i ≤ stamp f .middle b j) (e) :
    0 ≤ Pointer.step f e b i j ∧ normed f i ≤ 6*delta f e i j := by
  have u := (le_abs_self _).trans (step_bound f e b i j)
  unfold Pointer.step at *
  constructor <;> linarith only [l,u,(c.window mi e).2,(c.window mj e).1,
    room_mid (c.mem mi) (c.here _ mi),width_pos f (c.mem mi) .middle,
    width_pos f (c.mem mj) .middle]

theorem middle_test (c : Clock s I .middle b ε K₀ n) (mi : i ∈ I) (mj : j ∈ I)
    (a : f.R.atEnd e i = f.R.atEnd e j) (l : stamp f .middle b i ≤ stamp f .middle b j)
    (v : hard → Pointer.Strong f b e (c.mem mi) (f.sigma i) 1 ∧
      stamp f .middle b i + normed f i ≤ stamp f .middle b j) :
    Pointer.Test f e (c.mem mi) j (f.sigma i) (orient ε e) hard (distance f e i j) :=
  Pointer.middle c.aim c.mem mi (c.mem mj) a (c.here _ mi) (c.window mi) (c.window mj) l
    (fun h => ⟨(v h).1,forward c mi mj (v h).2 e⟩)

end
end Voronoi.Voyage
