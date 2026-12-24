import Voronoi.Encounter.Ratio

/-!
# An intervening long-row observation gives a calm pair
-/

namespace Voronoi.Encounter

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
variable {q : Finset S.label → ℤ}
open Voyage

theorem quiet (c : Notches.Family s I b ε K₀ n m)
    (mi : i ∈ I) (mk : k ∈ I) (q : f.R.short i = f.R.short k)
    (u : Notches.tick f i = Notches.tick f k) (e) :
    10^15 * |Pointer.step f e b i k| ≤ theta f i := by
  have x : normed f i ≤ 10^80 * theta f i := by
    rw [normed,theta,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (c.here _ mi).2 (S.positive_r _ (c.mem mi)).le
  linarith only [c.small mi mk q u e,x,step_bound f e b i k]

theorem turn (c : Notches.Family s I b ε K₀ n m) (mi : i ∈ I) (mj : j ∈ I)
    (mk : k ∈ I) (r : f.R.long e i = f.R.long e j) (q : f.R.short i = f.R.short k)
    (u : Notches.tick f i = Notches.tick f k)
    (l : stamp f .middle b i ≤ stamp f .middle b j)
    (y : stamp f .middle b j ≤ stamp f .middle b k) : Beam.Pair f e i j := by
  have x := quiet c mi mk q u e
  have d := arc (c.mem mi) (c.mem mj) (e:=e) (congrArg Prod.fst r) c.aim.caps
  apply calm (c.mem mi) (c.mem mj) r
  have z := contract f c.scalar (c.mem mi)
  have w := contract f c.scalar (c.mem mj)
  have a := (le_abs_self (Pointer.step f e b i k))
  have g : 10^15 * Pointer.step f e b i k ≤ theta f i := by linarith only [a,x]
  rcases le_total 0 (Pointer.step f e b i j) with t|t
  · rw [abs_of_nonneg t] at d
    unfold Pointer.step at g d
    linarith only [w,z,g,d,(c.window mk e).1,(c.window mj e).2,y,
      width_pos f (c.mem mk) .middle,width_pos f (c.mem mi) .middle,width_pos f (c.mem mj) .middle]
  rw [abs_of_nonpos t] at d
  unfold Pointer.step at d
  linarith only [w,z,d,(c.window mi e).2,(c.window mj e).1,l,
    width_pos f (c.mem mi) .middle,width_pos f (c.mem mj) .middle]

end
end Voronoi.Encounter
