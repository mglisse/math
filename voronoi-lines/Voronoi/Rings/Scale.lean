import Voronoi.Rings.Aspects
import Voronoi.Rings.Reduction

/-!
# Two angular scales independent of the origin
-/

namespace Voronoi.Rings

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
variable {κ₁ : Type} {tag : Finset S.label → κ₁} {h : ℕ}
variable {I₁ : Finset (Finset S.label)} {b : Option Bool}
open Bend
variable {big : Bool}

/-- A square of the large H length already dominates the largest
permitted product of common radius with diameter. Thus neither
scale needs to be chosen as a function of the group's origin. -/
def exponent (big : Bool) : ℤ := if big then 540 else 955

def size (f : Model S p) (big : Bool) (i : Finset S.label) :=
  reach f i (exponent big)

def error (f : Model S p) (big : Bool) (i : Finset S.label) :=
  size f big i / S.r i

theorem positive (f : Model S p) (big : Bool) (i : Finset S.label) :
    0 < size f big i := Bend.pos ..

theorem actual (f : Model S p) (big : Bool) (mi : i ∈ S.M) :
    0 < error f big i := div_pos (positive ..) (S.positive_r _ mi)

theorem basic (f : Model S p) (big : Bool) (mi : i ∈ S.M) :
    10^100*Peak.localBound f i ≤ size f big i :=
  gap f mi (by cases big <;> decide : 20 < exponent big)

theorem above (f : Model S p) (big : Bool) (mi : i ∈ S.M) :
    S.d i ≤ size f big i := by
  linarith only [under f mi,basic f big mi,S.positive_d _ mi]

theorem square (f : Model S p) (big : Bool) (mi : i ∈ S.M) :
    Peak.farBound f i * S.d i ≤ size f big i ^ 2 := by
  refine (mul_le_mul_of_nonneg_left (Ticks.upper (S.d i)).le (Bend.pos f i 1020).le).trans ?_
  unfold size reach
  rw [sq,←Ticks.add,←Ticks.add,Ticks.le]
  have v := f.enough mi
  change _ + (D₀[i]+1) ≤ _
  unfold level
  cases big <;> norm_num [exponent] <;> omega

theorem near (mi : i ∈ S.M) (v : Within f O i) (big : Bool) (mx : x ∈ i) :
    dist (S.Q i x) O ≤ size f big i := by
  linarith only [v.1,under f mi,basic f big mi,S.positive_d _ mi,Scene.any f mi mx,
    dist_triangle (S.Q i x) (f.pos i) O]

theorem far (mi : i ∈ S.M) (v : Wide f O T i) (big : Bool) (mx : x ∈ i) :
    dist (S.Q i x) O ≤ 3*T ∧ T * S.d i ≤ size f big i ^ 2 := by
  refine ⟨?_,(mul_le_mul_of_nonneg_right v.2.2 (S.positive_d _ mi).le).trans (square f big mi)⟩
  linarith only [v.1,v.2.1,Beam.late f mi,S.positive_d _ mi,Scene.any f mi mx,
    dist_triangle (S.Q i x) (f.pos i) O]

theorem level_error (f : Model S p) (big : Bool) (mi : i ∈ S.M) :
    level f i (exponent big)-Ticks.tick (S.r i)-1 ≤ Ticks.tick (error f big i) ∧
    Ticks.tick (error f big i) ≤ level f i (exponent big)-Ticks.tick (S.r i) := by
  have v := Ticks.div (positive f big i) (S.positive_r _ mi)
  unfold size reach at v
  rwa [Ticks.exact_level] at v

end
end Voronoi.Rings
