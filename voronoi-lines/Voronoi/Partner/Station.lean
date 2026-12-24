import Voronoi.Partner.Chord
import Voronoi.Partner.Errors

/-!
# Using the more favorable of the two station inequalities
-/

namespace Voronoi.Partner

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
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
variable {κ₁ : Type} {tag : Finset S.label → κ₁} {h : ℕ}
variable {I₁ : Finset (Finset S.label)} {b : Option Bool}
open Bend
variable {big : Bool}
open Rings

def step (f : Model S p) (e : Bool) (i j : Finset S.label) :=
  Travel.step S i j (f.R.atEnd e i)

namespace Pair
variable (a : Pair f e i j)
include a

theorem travel : |step f e i j| = dist (point f e j) (point f e i) := by
  unfold step Dial.point
  rw [←Travel.length,dist_eq_norm,←a.hit.left]

theorem angle : ShortPairs.angle S i j (f.R.atEnd e i) = delta f e i j := by
  unfold delta pole
  rw [←a.hit.left]
  rfl

theorem close (sign : 0 ≤ step f e i j * along f e i) :
    10*dist (point f e j) (point f e i) < S.d i := by
  have mi := a.hit.mem
  have mj := a.hit.later
  have ri := S.positive_r _ mi
  have rj := S.positive_r _ mj
  have p := div_pos rj ri
  have one : 1 ≤ factor f i := by linarith only [Partner.large f mi]
  have z : 1 ≤ factor f i * (S.r j/S.r i) := by
    rw [←mul_div_assoc,le_div_iff₀ ri,one_mul]
    exact a.low
  have m : |step f e i j| ≤ factor f i*S.d i := a.travel.trans_le a.motion
  have g : S.r j/S.r i ≤ factor f i := (div_le_iff₀ ri).mpr a.high
  have l := Nesting.slip_le S i j (f.R.atEnd e i) (f.R.atEnd (!e) i)
  rw [wide,tilt] at l
  obtain ⟨b₁,b₂⟩ := projected mi a.large e
  have v := slip one (S.positive_d _ mi) (width_zero f i) (f.ps mi).le
    (width mi a.large) (slope mi a.large) p g b₁
    (by linarith only [f.pl mi,Dial.short f mi]) m l
  have w := Nesting.station (f.roles.both mi e) mj (a.hit.left ▸ role f mj e)
    p (div_mul_cancel₀ _ ri.ne')
  rw [tilt,a.angle,mul_assoc 2 (S.r i)] at w
  rw [←a.travel]
  exact signed (Partner.large f mi) p z (norm_nonneg _)
    (le_add_of_nonneg_right (mul_nonneg (mul_nonneg p.le (abs_nonneg _)) (f.ps mi).le))
    v (f.pl mi) b₁ b₂ a.turn (Dial.short f mi) sign w

theorem band (sign : 0 ≤ step f e i j * along f e i) :
    Guard.band S i = Guard.band S j := by
  by_contra v
  have h := a.hit.away v (Or.inl rfl)
  rw [a.hit.left] at h
  have w := a.close sign
  unfold Dial.point at w
  rw [a.hit.left,dist_comm] at w
  linarith only [h,w,S.positive_d _ a.hit.later]

end Pair

end
end Voronoi.Partner
