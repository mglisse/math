import Voronoi.Plot.Model

/-!
# Slack in the short chord bounds
-/

namespace Voronoi.Plot

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V : R3} {d r s c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
variable {p : Parameters χ} {o : ℤ}

namespace Model
variable (f : Model S p)

theorem ps (m : i ∈ S.M) : 0 < f.sigma i := by
  rcases (Chords.slope_nonneg S (f.R.x i) (f.R.y i)).eq_or_lt with h|h
  · have e : f.width i = f.len i := (f.chord m).first.symm.trans (ShortPairs.parallel h.symm)
    have v := f.small m
    have r := f.pl m
    have l : f.a i ≤ 1 := (le_mul_of_one_le_left (f.pa m).le
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 10))).trans v
    have w : (10:ℝ)^40*f.width i < f.a i*f.len i ∨
        (10:ℝ)^40*f.width i < f.sigma i*S.d i := (f.chord m).width
    have z : f.sigma i = 0 := h.symm
    rw [e,z,zero_mul] at w
    rcases w with t|t <;> linarith only [r,t,mul_le_mul_of_nonneg_right l r.le]
  exact h

theorem ratio (m : i ∈ S.M) : 0 < f.H i := div_pos (f.pl m) (f.ps m)

theorem identity (m : i ∈ S.M) : f.H i * f.sigma i = f.len i :=
  div_mul_cancel₀ _ (f.ps m).ne'

theorem transverse : f.width i ≤ f.len i := Powers.width_le ..

theorem one (m : i ∈ S.M) : 1 ≤ f.Q i := le_trans
  (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 10)) (f.power m)

theorem factor (m : i ∈ S.M) : f.Q i^101 ≤ (2/f.a i)^101 := by
  apply pow_le_pow_left₀ (f.pq m).le
  rw [div_eq_mul_inv]
  exact le_mul_of_one_le_left (f.pq m).le (by norm_num)

theorem short (m : i ∈ S.M) : f.Q i^101*f.len i < S.d i :=
  (mul_le_mul_of_nonneg_right (f.factor m) (f.pl m).le).trans_lt (f.chord m).length

theorem slope (m : i ∈ S.M) : f.Q i^101*f.sigma i < 1 :=
  (mul_le_mul_of_nonneg_right (f.factor m) (f.ps m).le).trans_lt (f.chord m).gap

theorem few (m : i ∈ S.M) : 10^220*f.Q i^16 ≤ f.Q i^100 := by
  have g : (10:ℝ)^220 ≤ f.Q i :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 220 ≤ 300)).trans (f.power m)
  exact (mul_le_mul_of_nonneg_right g (pow_nonneg (f.pq m).le 16)).trans
    ((pow_succ' (f.Q i) 16).symm.le.trans (pow_le_pow_right₀ (f.one m) (by decide)))

theorem thin (m : i ∈ S.M) : f.Q i^100*f.len i < f.height i := by
  apply lt_of_mul_lt_mul_left _ (f.pq m).le
  rw [←mul_assoc,←pow_succ',height,←mul_assoc,f.qa m,one_mul]
  exact f.short m

theorem tiny (m : i ∈ S.M) : 10^220*f.len i < f.height i := by
  have l := (le_mul_of_one_le_right (by positivity : 0 ≤ (10:ℝ)^220)
    (one_le_pow₀ (n:=16) (f.one m))).trans (f.few m)
  exact (mul_le_mul_of_nonneg_right l (f.pl m).le).trans_lt (f.thin m)

theorem origin (m : i ∈ S.M) : f.len i ≤ f.height i :=
  (le_mul_of_one_le_left (f.pl m).le (one_le_pow₀ (f.one m))).trans (f.thin m).le

theorem fine (m : i ∈ S.M) : 10^300*f.height i ≤ S.d i := by
  rw [height,←mul_assoc]
  exact mul_le_of_le_one_left (S.positive_d _ m).le (f.small m)

theorem deep (m : i ∈ S.M) : 101*f.q i + Ticks.tick (f.len i) ≤ Ticks.tick (S.d i) := by
  have z := Ticks.pow (f.pq m) 101
  norm_num only [Nat.cast_ofNat] at z
  exact (add_le_add_left z.1 _).trans ((Ticks.mul (pow_pos (f.pq m) _) (f.pl m)).1.trans
    (Ticks.mono (mul_pos (pow_pos (f.pq m) _) (f.pl m)) (f.short m).le))

theorem enough_gap (m : i ∈ S.M) : 101*f.q i + Ticks.tick (f.sigma i) ≤ 0 := by
  have z := Ticks.pow (f.pq m) 101
  norm_num only [Nat.cast_ofNat] at z
  exact (add_le_add_left z.1 _).trans ((Ticks.mul (pow_pos (f.pq m) _) (f.ps m)).1.trans
    ((Ticks.mono (mul_pos (pow_pos (f.pq m) _) (f.ps m)) (f.slope m).le).trans_eq Ticks.tick_one))

end Model

end
end Voronoi.Plot
