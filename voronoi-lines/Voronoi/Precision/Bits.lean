import Voronoi.Precision.Bands

/-!
# Polylogarithmic precision costs one more power of the double logarithm
-/

namespace Voronoi.Precision

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {ι : Type} {L₁ : ι → Site R3} {M₀ : Finset (Finset ι)}
variable {r₀ : Finset ι → ℕ} {u₀ : ι × ι → ℕ}
open Arbitrary Filter
open scoped Topology
variable {B₀ : ι → Site R3} {j₀ : Type} {v₀ : j₀ ↪ ι}

/-- For gaps bounded below by the reciprocal of n to the power
d (1 + floor(log₂ n))^m, we need only O(d + (m+1) log log n) bands. -/
def bands (d m n : ℕ) := d + (m+1)*(Nat.log 2 (levels n)+1)

theorem large (n d m : ℕ) :
    (n:ℝ)^(d*(Nat.log 2 n+1)^m) ≤ ceiling (bands d m n) := by
  let L := levels n
  let a := Nat.log 2 L + 1
  have v : n ≤ 2^L := (Nat.le_self_pow (by decide : 4 ≠ 0) n).trans (levels_large n).le
  have h : Nat.log 2 n+1 ≤ L := Nat.succ_le_succ (Nat.log_mono_right
    (Nat.le_self_pow (by decide : 4 ≠ 0) n))
  have b : L ≤ 2^a := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have c := Nat.mul_le_mul (Nat.lt_two_pow_self (n:=d)).le
    (Nat.mul_le_mul (Nat.pow_le_pow_left (h.trans b) m) b)
  have e : L*(d*(Nat.log 2 n+1)^m) ≤ 2^(bands d m n) := by
    refine le_trans (le_of_eq (by ring : _ = d*((Nat.log 2 n+1)^m*L))) (c.trans_eq ?_)
    change _ = 2^(d+(m+1)*a)
    conv_rhs => rw [pow_add,mul_comm (m+1),pow_mul,pow_succ]
  calc
    _ ≤ ((2:ℝ)^L)^(d*(Nat.log 2 n+1)^m) :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast v) _
    _ ≤ _ := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) e

theorem cost_bits (pn : 1 ≤ n) (d m : ℕ) :
    (bands d m n : ℝ)+4 ≤ (d+m+5:ℝ)*Repetition.second*(1+Real.log (1+Real.log (n:ℝ))) := by
  have v : bands d m n + 4 ≤ (d+m+5)*(Nat.log 2 (levels n)+2) := by
    unfold bands
    nlinarith
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Repetition.double_bound pn) (by positivity))
  exact_mod_cast v

end
end Voronoi.Precision
