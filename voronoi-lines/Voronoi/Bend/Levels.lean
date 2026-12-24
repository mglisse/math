import Voronoi.Slide.Remaining
import Voronoi.Passes.Next

/-!
# Comparing intermediate powers of the aspect
-/

namespace Voronoi.Bend

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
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
variable {a₁' b₁' : ℤ}

/-- Diameter times the aspect to a power in thousandths.
Both logarithms are rounded before this operation. -/
def level (f : Model S p) (i : Finset S.label) (a : ℤ) := D₀[i]+a*f.q i/1000
def reach (f : Model S p) (i : Finset S.label) (a : ℤ) := Ticks.pow16 (level f i a)

def Big (f : Model S p) (i : Finset S.label) := reach f i 950 ≤ f.H i
def Small (f : Model S p) (i : Finset S.label) := f.H i ≤ reach f i 950

theorem pos (f : Model S p) (i : Finset S.label) (a : ℤ) : 0 < reach f i a := Ticks.pos _

theorem gap (f : Model S p) (mi : i ∈ S.M) (h : a₁' < b₁') :
    10^100*reach f i a₁' ≤ reach f i b₁' := by
  have z : (10:ℝ)^100 ≤ Ticks.pow16 100 := by norm_num [Ticks.pow16]
  apply (mul_le_mul_of_nonneg_right z (pos f i a₁').le).trans
  unfold reach
  rw [←Ticks.add,Ticks.le]
  have v := f.enough mi
  have w := mul_le_mul_of_nonneg_right (show a₁'+1 ≤ b₁' by omega)
    (show 0 ≤ f.q i by omega)
  rw [add_mul,one_mul] at w
  unfold level
  omega

theorem sooner (f : Model S p) (mi : i ∈ S.M) (h : a₁' ≤ b₁') :
    reach f i a₁' ≤ reach f i b₁' := by
  have v := f.enough mi
  have := mul_le_mul_of_nonneg_right h (by omega : 0 ≤ f.q i)
  apply Ticks.grow
  unfold level
  omega

theorem pressure (f : Model S p) (mi : i ∈ S.M) :
    reach f i 1000 ≤ f.t i := by
  apply Ticks.above (f.pt mi)
  have a : D₀[i]+f.q i ≤ Ticks.tick (f.t i) := (f.raised mi).1
  unfold level
  omega

theorem ahead (s : Scene f) (mi : i ∈ S.M) :
    10^100*(s.coarse i).radius ≤ reach f i 850 := by
  have z : (10:ℝ)^100 ≤ Ticks.pow16 100 := by norm_num [Ticks.pow16]
  apply (mul_le_mul_of_nonneg_right z (s.coarse i).pos.le).trans
  unfold reach level
  rw [s.basic mi,←Ticks.add,Ticks.le]
  have v := f.enough mi
  have w := f.w mi s.offset
  unfold Scene.W
  omega

theorem fast (s : Scene f) (mi : i ∈ S.M) :
    (s.coarse i).radius ≤ reach f i 850 :=
  (le_mul_of_one_le_left (s.coarse i).pos.le
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 10))).trans (ahead s mi)

end
end Voronoi.Bend
