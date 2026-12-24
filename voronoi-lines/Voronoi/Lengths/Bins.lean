import Voronoi.Accounts.Count
import Voronoi.Tilted.Count

/-!
# Choosing the scale used to constrain the shortest chord
-/

namespace Voronoi.Lengths

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs
variable {b : Finset S.label → ℕ}
open Powers
variable {f : Frame R3} {o o' o₁ o₂ : Bool} {π : ℕ → ℕ}

def exponent (k : ℕ) := 5*k + 10

theorem units (P : Angles χ) :
    ∃ c ε η J, Rising.Units P c ε η J 1 ∧ ceiling 6*c ≤ 1 := by
  let K := max 1 (ceiling 6/Rising.base P)
  have pk : 1 ≤ K := le_max_left ..
  obtain ⟨c,ε,η,J,g⟩ := Rising.units P pk
  have high : ceiling 6 ≤ Rising.base P*K :=
    (div_le_iff₀' (Rising.positive P)).mp (le_max_right ..)
  exact ⟨c,ε,η,J,⟨g.toSetup,le_rfl,g.low,pk.trans g.banded,g.large,g.narrow,
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pk (Rising.positive P).le)
      g.pos.le).trans g.room⟩,(mul_le_mul_of_nonneg_right high g.pos.le).trans g.room⟩

structure Range (A : ℝ) (m : ℕ) : Prop where
  high : 10^8 ≤ ceiling m
  low : ceiling m^2*A ≤ 1
  top : 1 ≤ (ceiling m^2)^2*A

theorem choose (h : 0 < A) (d : ceiling 6*A ≤ 1) : ∃ m, Range A m := by
  have ex : ∃ q, 1 ≤ ceiling (q+7)*A := by
    obtain ⟨q,v⟩ := pow_unbounded_of_one_lt (1/A) (by norm_num : (1:ℝ) < 2)
    refine ⟨q,(div_le_iff₀ h).mp (v.le.trans ?_)⟩
    exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      ((Nat.le_add_right q 7).trans (Nat.lt_two_pow_self (n:=q+7)).le)
  have e := Nat.find_spec ex
  refine ⟨Nat.find ex+5,?_,?_,?_⟩
  · exact (show 10^8 ≤ ceiling 5 by norm_num [ceiling]).trans
      (inc.monotone (Nat.le_add_left _ _))
  · rw [← twice]
    cases v : Nat.find ex with
    | zero => exact d
    | succ q =>
      exact le_of_not_ge (Nat.find_min ex (show q < Nat.find ex by omega))
  rw [← twice,← twice]
  exact e

theorem Range.big (p : Range A m) (k : ℕ) :
    10^50 ≤ Tables.power (exponent k) m := by
  have h := pow_le_pow_left₀ (by norm_num) p.high 10
  exact (le_trans (by norm_num : (10:ℝ)^50 ≤ (10^8)^10) h).trans
    (pow_le_pow_right₀ (one_le_ceiling _) (Nat.le_add_left _ _))

theorem Range.lower (p : Range A m) (pa : 0 < A) (k : ℕ) :
    1 ≤ Tables.power (exponent k) m*A := by
  have g := p.top
  rw [← pow_mul] at g
  exact g.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (one_le_ceiling m) (by unfold exponent; omega)) pa.le)

end
end Voronoi.Lengths
