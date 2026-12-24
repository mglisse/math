import Voronoi.Sentry.Step

/-!
# Price comparisons at two successive short requests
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

namespace Step
variable (b : Step s i j)
include b

theorem jump :
    10^6 * (1000*(s.coarse i).radius)^2 ≤ slack f j*S.d i^2 := by
  let D := 1000*(s.coarse i).radius
  have p := mul_pos (by norm_num : (0:ℝ) < 1000) (s.coarse i).pos
  have a : (10:ℝ)^6 ≤ Ticks.pow16 6 := by norm_num [Ticks.pow16]
  have z : 10^6 * Dial.cost f i D ≤ slack f j*f.t i := by
    apply le_of_lt
    apply Ticks.jump (Dial.positive f b.mem p) (mul_pos (Ticks.pos _) (f.pt b.mem)) a
    rw [Ticks.shift _ (f.pt b.mem)]
    have t : D₀[i]+f.q i ≤ Ticks.tick (f.t i) := (f.raised b.mem).1
    have := approx f b.later
    have := b.distant
    have := f.enough b.later
    have := Dial.price s b.mem
    omega
  apply le_of_mul_le_mul_left _ (f.pt b.mem)
  have := mul_le_mul_of_nonneg_right z (sq_nonneg (S.d i))
  rw [mul_assoc,Dial.exact f b.mem] at this
  unfold D at this
  linarith only [this]

theorem allowance : 10^10*slack f j*f.t i ≤ fee s j := by
  have z : (10:ℝ)^10 ≤ Ticks.pow16 10 := by norm_num [Ticks.pow16]
  rw [mul_assoc]
  apply le_of_lt
  apply Ticks.jump (mul_pos (Ticks.pos _) (f.pt b.mem)) (Ticks.pos _) z
  rw [Ticks.shift _ (f.pt b.mem),Ticks.exact_level]
  have := approx f b.later
  have := b.distant
  have := f.enough b.later
  have := Ramp.higher b.mem b.later b.high
  have := f.raised b.mem
  have v := s.order b.mem
  unfold cap
  unfold Model.diam at v
  omega

theorem charge : 10^10*Dial.cost f i (1000*(s.coarse i).radius) ≤ fee s j := by
  have z : (10:ℝ)^10 ≤ Ticks.pow16 10 := by norm_num [Ticks.pow16]
  apply le_of_lt
  apply Ticks.jump (Dial.positive f b.mem (mul_pos (by norm_num) (s.coarse i).pos)) (Ticks.pos _) z
  rw [Ticks.exact_level]
  have := approx f b.later
  have := b.distant
  have := f.enough b.later
  have := Ramp.higher b.mem b.later b.high
  have := Dial.price s b.mem
  have := s.order b.mem
  unfold cap
  omega

theorem cross (d : Step s j k) :
    10^20 * Dial.cost f i (max (S.d i) (s.coarse i).radius) ≤ (s.coarse k).radius := by
  rw [max_eq_right (s.scale b.mem).le]
  have v := (s.coarse i).pos
  have z : (10:ℝ)^20 ≤ Ticks.pow16 20 := by norm_num [Ticks.pow16]
  apply (mul_le_mul_of_nonneg_left (Dial.mono f b.mem v.le
    (by linarith only [v] : (s.coarse i).radius ≤ 1000*(s.coarse i).radius))
    (by norm_num : (0:ℝ) ≤ 10^20)).trans
  apply le_of_lt
  apply Ticks.jump (Dial.positive f b.mem (mul_pos (by norm_num) v)) (s.coarse k).pos z
  rw [s.basic d.later,Ticks.exact_level]
  have := b.distant
  have := f.enough b.mem
  have := Ramp.higher b.mem b.later b.high
  have := d.spread
  have := s.order b.mem
  have := Dial.price s b.mem
  omega

end Step

end
end Voronoi.Sentry
