import Voronoi.Encounter.Test

/-!
# The angular accuracy in one band on a calm long pair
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

theorem compare (a : Beam.Pair f e i j) (h : Guard.band S i = Guard.band S j) :
    Ticks.tick (theta f j) ≤ Ticks.tick (theta f i)+15 := by
  have x : D₀[j] ≤ 2+D₀[i] := by
    apply Ticks.between (S.positive_d _ a.mem) (S.positive_d _ a.later)
    exact (a.symm.same h.symm).trans (mul_le_mul_of_nonneg_right
      (by norm_num [Ticks.pow16]) (S.positive_d _ a.mem).le)
  have r : Ticks.tick (S.r i) ≤ 1 + Ticks.tick (S.r j) := by
    apply Ticks.between (S.positive_r _ a.later) (S.positive_r _ a.mem)
    exact (Dial.same a.mem a.later h).trans (mul_le_mul_of_nonneg_right
      (by norm_num [Ticks.pow16]) (S.positive_r _ a.later).le)
  have := a.width
  have := f.raised a.mem
  have := f.raised a.later
  have := Ticks.div (f.pt a.mem) (S.positive_r _ a.mem)
  have := Ticks.div (f.pt a.later) (S.positive_r _ a.later)
  unfold theta
  unfold Model.diam at *
  omega

theorem ratio (a : Beam.Pair f e i j) (h : Guard.band S i = Guard.band S j) :
    theta f j ≤ 10^20 * theta f i := by
  have u := compare a h
  have x := (Ticks.upper (theta f j)).le.trans (Ticks.grow
    (by omega : Ticks.tick (theta f j)+1 ≤ 16 + Ticks.tick (theta f i)))
  rw [Ticks.add] at x
  exact x.trans (mul_le_mul (by norm_num [Ticks.pow16]) (Ticks.lower (tp f a.mem))
    (Ticks.pos _).le (by norm_num))

end
end Voronoi.Encounter
