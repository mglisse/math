import Voronoi.Sentry.Price

/-!
# Comparing the two witnesses of a repeated long pair
-/

namespace Voronoi.Sentry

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
open Beam

/-- The witness may have left the set being counted. Keep its membership
in the original sample, including the common choice of transverse signs. -/
structure Witness (s : Scene f) (i j : Finset S.label) : Prop where
  mem : i ∈ S.M
  later : j ∈ S.M
  pair : f.R.short i = f.R.short j
  near : ∀ e, dist (point f e i) (point f e j) ≤ 20*(s.coarse j).radius
  high : s.W j - key f j/1000 ≤ Ticks.tick (f.height i)
  low : Ticks.tick (f.t i) < cap s j
  radii : S.r j ≤ slack f j*S.r i
  change : ∀ e, S.r j*delta f e i j ≤ fee s j

def Seen (s : Scene f) (j : Finset S.label) := ∃ i, Witness s i j

def reach (s : Scene f) (i j : Finset S.label) := max (S.d i) (1000*(s.coarse j).radius)

namespace Witness
variable (u : Witness s i j) (v : Witness s k l)
include u

theorem paid : Dial.cost f i (reach s i j) ≤ fee s j := by
  apply le_of_lt
  apply Ticks.below
  unfold reach
  rcases max_choice (S.d i) (1000*(s.coarse j).radius) with h|h
  · rw [h,Dial.base f u.mem]
    exact u.low
  rw [h]
  have z : (1000:ℝ) ≤ Ticks.pow16 3 := by norm_num [Ticks.pow16]
  have d := (s.coarse j).pos
  have b := mul_pos (by norm_num : (0:ℝ) < 1000) d
  have l := Ticks.between d b (mul_le_mul_of_nonneg_right z d.le)
  have eq : Ticks.tick (s.coarse j).radius = s.W j := by rw [s.basic u.later,Ticks.exact_level]
  rw [eq] at l
  have y := Dial.bounds f u.mem b
  have a := f.lowered u.mem
  have := u.high
  have w := approx f u.later
  norm_num at w
  unfold cap
  unfold Model.diam at y
  omega

include v

theorem test (a : f.R.long e j = f.R.long e l) (g : s.coarse j = s.coarse l) :
    Watch f e i k (reach s i j) := by
  have t : f.R.atEnd e j = f.R.atEnd e l := congrArg Prod.fst a
  refine ⟨u.mem,v.mem,(common u.pair e).trans (t.trans (common v.pair e).symm),
    le_max_left ..,le_trans ?_ (le_max_right ..)⟩
  have w := v.near e
  rw [←g] at w
  have z := Dial.coarse s u.later v.later (g.le.trans (Dial.branch s v.later)) e
  linarith only [w,z,u.near e,(s.coarse j).pos,
    dist_triangle (point f e k) (point f e l) (point f e i),
    dist_triangle_right (point f e l) (point f e i) (point f e j)]

theorem estimate (a : f.R.long e j = f.R.long e l) (g : s.coarse j = s.coarse l)
    (r : S.r i ≤ S.r k) :
    S.r i * delta f e i k ≤ 10^9*fee s j := by
  have z := Dial.upper s (u.test v a g) (v.test u a.symm g.symm) r
  exact z.le.trans (mul_le_mul_of_nonneg_left (max_le u.paid
    (v.paid.trans_eq (same_fee v.later u.later g.symm))) (by norm_num))

end Witness

end
end Voronoi.Sentry
