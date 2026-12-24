import Voronoi.Rings.Scale

/-!
# Mixed scale comparisons from the long chord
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

/-- A fixed comparison constant can be absorbed in one thousandth
of the logarithmic aspect ratio. -/
structure Cap (p : Plot.Parameters χ) (K : ℝ) : Prop where
  positive : 0 < K
  small : K ≤ Ticks.pow16 (p.depth/1000)

def bound (big : Bool) : ℤ := if big then 650 else 985

theorem measure (a : Beam.Pair f e i j) :
    Ticks.tick (S.r i) + D₀[j] ≤ Ticks.tick (S.r j) + D₀[i] + 2 := by
  have v := a.symm
  have z : S.r i * S.d j ≤ Ticks.pow16 1 * (S.r j * S.d i) := by
    have d := Beam.ratio v.first v.next v.angle_le
    rw [show Ticks.pow16 1 = 16 by norm_num [Ticks.pow16]]
    linarith only [d,mul_pos (S.positive_r _ a.later) (S.positive_d _ a.mem)]
  have l := Ticks.between (mul_pos (S.positive_r _ a.later) (S.positive_d _ a.mem))
    (mul_pos (S.positive_r _ a.mem) (S.positive_d _ a.later)) z
  have := Ticks.mul (S.positive_r _ a.later) (S.positive_d _ a.mem)
  have := Ticks.mul (S.positive_r _ a.mem) (S.positive_d _ a.later)
  unfold Model.diam
  omega

theorem mixed (g : Cap p K) (mi : i ∈ S.M) (mj : j ∈ S.M)
    (r : Ticks.tick (S.r i) + D₀[j] ≤ Ticks.tick (S.r j) + D₀[i] + 2)
    (q : 1000*f.q j ≤ 1022*f.q i) (big : Bool) :
    S.r i * (K * error f big j) ≤ reach f i (bound big) := by
  have k := Ticks.mono g.positive g.small
  rw [Ticks.exact_level] at k
  have d := Ticks.mul (S.positive_r _ mi) (mul_pos g.positive (actual f big mj))
  have b := Ticks.mul g.positive (actual f big mj)
  have w := level_error f big mj
  have := f.high mi
  have := f.enough mi
  apply (Ticks.upper _).le.trans
  apply Ticks.grow
  unfold level at *
  cases big <;> norm_num [exponent,bound] at w ⊢ <;> omega

theorem direct (f : Model S p) (g : Cap p K) (mi : i ∈ S.M) (big : Bool) :
    S.r i * (K * error f big i) ≤ reach f i (bound big) :=
  mixed g mi mi (by omega) (by have := f.enough mi; omega) big

theorem similar (a : Beam.Pair f e i j) (h : Guard.band S i = Guard.band S j)
    (big : Bool) : Ticks.tick (error f big j) ≤ Ticks.tick (error f big i)+12 := by
  have d : D₀[j] ≤ 2+D₀[i] := by
    apply Ticks.between (S.positive_d _ a.mem) (S.positive_d _ a.later)
    exact (a.symm.same h.symm).trans (mul_le_mul_of_nonneg_right
      (by norm_num [Ticks.pow16]) (S.positive_d _ a.mem).le)
  have r : Ticks.tick (S.r i) ≤ 1 + Ticks.tick (S.r j) := by
    apply Ticks.between (S.positive_r _ a.later) (S.positive_r _ a.mem)
    exact (Dial.same a.mem a.later h).trans (mul_le_mul_of_nonneg_right
      (by norm_num [Ticks.pow16]) (S.positive_r _ a.later).le)
  have := a.width
  have v := level_error f big a.mem
  have w := level_error f big a.later
  unfold level at v w
  cases big <;> norm_num [exponent] at v w <;> omega

end
end Voronoi.Rings
