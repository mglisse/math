import Voronoi.SquareBand.Count
import Voronoi.Precision.Bands

/-!
# A single square range meets at most three consecutive bands
-/

namespace Voronoi.SquareBand

open Finset Exponent Exponent.Count Exponent.Nearest Tier Budget Orders Short Transverse ContactOrder Breadth Paths Towers
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H K M R c ε η δ ξ z : ℝ} {N : R3} {χ : Option ℕ}
variable {P : Angles (some d)} {R₀ : Paths.Rule}
variable {α : Type} [LinearOrder α] {F : Finset (Finset α)}
variable {r : Finset α → ℕ} {u : α × α → Finset ℝ} {a : ℝ}

open Precision

theorem finite (a : ℝ) : ∃ q, a ≤ ceiling q := by
  obtain ⟨q,v⟩ := pow_unbounded_of_one_lt a (by norm_num : (1:ℝ) < 2)
  exact ⟨q,v.le.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (Nat.lt_two_pow_self (n:=q)).le)⟩

def band (a : ℝ) := Nat.find (finite a)

theorem upper (a : ℝ) : a ≤ ceiling (band a) := Nat.find_spec (finite a)

theorem fits (l : 1 ≤ a) : lower (band a) ≤ a ∧ a ≤ 2*(lower (band a))^2 := by
  have h := upper a
  cases e : band a with
  | zero =>
    rw [e] at h
    simpa [lower,ceiling] using And.intro l h
  | succ k =>
    have v := Nat.find_min (finite a) (show k < band a from e ▸ Nat.lt_succ_self _)
    rw [e,twice] at h
    rw [lower]
    exact ⟨(lt_of_not_ge v).le,by linarith only [h,sq_nonneg (ceiling k)]⟩

theorem window (p : 1 ≤ a) (l : a ≤ A) (h : A ≤ 2*a^2) :
    band A ∈ Icc (band a) (band a+2) := by
  refine mem_Icc.mpr ⟨Nat.find_min' (finite a) (l.trans (upper A)),Nat.find_min' (finite A) ?_⟩
  have b : 2 ≤ ceiling (band a) := le_self_pow₀ (by norm_num) (by positivity)
  have f := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) b 2
  rw [twice,twice]
  have e := pow_le_pow_left₀ (zero_le_one.trans p) (upper a) 2
  linarith only [h,e,mul_le_mul_of_nonneg_right
    (by linarith only [f] : 2 ≤ ceiling (band a)^2) (sq_nonneg (ceiling (band a)))]

end
end Voronoi.SquareBand
