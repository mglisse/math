import Voronoi.Bend.Step

/-!
# The cost of allowing movement within the coarse node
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

def loss (s : Scene f) (i : Finset S.label) := 10^6*bill s i/f.t i

theorem identity (s : Scene f) (m : i ∈ S.M) : loss s i*f.t i = 10^6*bill s i :=
  div_mul_cancel₀ _ (f.pt m).ne'

theorem large (s : Scene f) (m : i ∈ S.M) : 1 ≤ loss s i := by
  apply le_of_mul_le_mul_right _ (f.pt m)
  rw [identity s m]
  linarith only [base s m,bill_pos s m]

theorem minor (s : Scene f) (mi : i ∈ S.M) : 10^8*(loss s i*f.len i) ≤ S.d i := by
  have v : loss s i < f.Q i^2 := by
    apply (div_lt_iff₀ (f.pt mi)).mpr
    have z : (10:ℝ)^6 ≤ Ticks.pow16 6 := by norm_num [Ticks.pow16]
    apply Ticks.jump (bill_pos s mi) (mul_pos (sq_pos_of_pos (f.pq mi)) (f.pt mi)) z
    have a := Ticks.mul (sq_pos_of_pos (f.pq mi)) (f.pt mi)
    have w := Ticks.pow (f.pq mi) 2
    norm_num only [Nat.cast_ofNat] at w
    have t : Ticks.tick (bill s i) ≤ D₀[i]+2*f.q i := Dial.price s mi
    have l : D₀[i]+f.q i ≤ Ticks.tick (f.t i) := (f.raised mi).1
    have := f.enough mi
    unfold Model.q at *
    omega
  have a : 10^8 * loss s i ≤ f.Q i^101 := by
    have y : (10:ℝ)^8 ≤ f.Q i :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 8 ≤ 300)).trans (f.power mi)
    apply (mul_le_mul y v.le (zero_le_one.trans (large s mi)) (f.pq mi).le).trans
    rw [←pow_succ']
    exact pow_le_pow_right₀ (f.one mi) (by decide)
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_right a (f.pl mi).le).trans (f.short mi).le

namespace Step
variable (b : Step s i j)
include b

theorem jump (r : loss s i*S.r i ≤ S.r j) : Compass.AtLeast s (s.coarse i).radius i j := by
  have z := (le_mul_of_one_le_left (S.positive_r _ b.mem).le (large s b.mem)).trans r
  apply Compass.enough s b.mem b.pair z (s.short_travel b.mem).2
  intro e
  apply (b.watch e).jump s
  apply le_of_mul_le_mul_left _ (f.pt b.mem)
  have g : bill s i*S.d i^2 = f.t i*(1000*(s.coarse i).radius)^2 :=
    Dial.exact f b.mem _
  linarith only [mul_le_mul_of_nonneg_right r (mul_pos (f.pt b.mem)
      (sq_pos_of_pos (S.positive_d _ b.mem))).le,
    congrArg (fun z => z*S.r i*S.d i^2) (identity s b.mem),
    congrArg (fun z => S.r i*z) g]

theorem turn (r : S.r j ≤ loss s i*S.r i) (h : budget s i ≤ S.r j*delta f false i j) :
    Compass.AtLeast s (s.coarse i).radius i j := by
  apply Compass.both s b.mem b.later b.watch r (s.short_travel b.mem).2 _ _ _ h
  · rw [mul_assoc,identity s b.mem]
    unfold budget
    linarith only [bill_pos s b.mem]
  · change 10^10 * bill s i ≤ _
    unfold budget
    linarith only [bill_pos s b.mem]
  unfold budget
  linarith only [Dial.above s b.later b.low,(s.short_travel b.mem).2,base s b.mem,bill_pos s b.mem]

end Step

end
end Voronoi.Bend
