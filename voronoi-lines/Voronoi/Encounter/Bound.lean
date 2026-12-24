import Voronoi.Encounter.Line

/-!
# The comparison length dominates both diameters at either radius
-/

namespace Voronoi.Encounter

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
open Scalar
variable {q : Finset S.label → ℤ}
open Voyage

/-- In a calm pair the ratio of the radii loses only a small
fraction of the logarithmic aspect ratio. -/
theorem logs (a : Beam.Pair f e i j) (v : s.coarse i = s.coarse j) :
    1000*(Ticks.tick (S.r i)-Ticks.tick (S.r j)) ≤ 22 * f.q i := by
  have t := region a.mem a.later v
  have x := t.distance (show i ∈ ({i,j} : Finset _) by simp) (by simp) a
  have y := t.distance (by simp) (by simp) a.symm
  have z := t.aspect (by simp) (by simp) a
  have r := Rings.measure a
  have := f.enough a.mem
  omega

theorem capacity (a : Beam.Pair f e i j) (v : s.coarse i = s.coarse j)
    (mk : k ∈ S.M) (z : Guard.band S j = Guard.band S k) :
    10^21 * (s.coarse i).radius ≤ S.r k * width f .middle i := by
  have r : Ticks.tick (S.r j) ≤ 1 + Ticks.tick (S.r k) :=
    Ticks.between (S.positive_r _ mk) (S.positive_r _ a.later)
      ((Dial.same a.later mk z).trans (mul_le_mul_of_nonneg_right
        (by norm_num [Ticks.pow16]) (S.positive_r _ mk).le))
  have b := Ticks.mul (S.positive_r _ mk) (width_pos f a.mem .middle)
  have w := Rings.level_error f true a.mem
  change _ ≤ Ticks.tick (width f .middle i) ∧ Ticks.tick (width f .middle i) ≤ _ at w
  refine le_trans (mul_le_mul_of_nonneg_right
    (by norm_num [Ticks.pow16] : (10:ℝ)^21 ≤ Ticks.pow16 21) (s.coarse i).pos.le) ?_
  rw [s.basic a.mem,←Ticks.add]
  apply Ticks.above (mul_pos (S.positive_r _ mk) (width_pos f a.mem _))
  have := f.w a.mem s.offset
  have := f.enough a.mem
  have := logs a v
  unfold Scene.W
  norm_num [Bend.level,Rings.exponent] at w
  omega

end
end Voronoi.Encounter
