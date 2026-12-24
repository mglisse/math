import Voronoi.Tier.Algebra

/-!
# Exponentiation and estimates via binary length
-/

namespace Voronoi.Tier

open Finset Towers Ledger
open scoped Classical
noncomputable section

variable {a b k n d i j m r s h t : ℕ} {f g x y z : ℕ → ℕ}
open Repetition (bits bits_large)
open Agreement (steps)
variable {μ : Basis}

theorem Rate.power (a : Rate μ (d+1) f) (b : Rate μ d g) :
    Rate μ (d+1) (fun h => f h ^ g h) :=
  succ.mpr ((((succ.mp a).mul b).add (.const 1)).mono fun _ => bit_pow ..)

theorem Rate.exp (a : Rate μ d f) (b : ℕ) : Rate μ (d+1) (fun h => b ^ f h) :=
  (Rate.const b).power a

theorem Rate.base (a : Rate μ d (fun h => 2^(f h))) (k : ℕ) :
    Rate μ d (fun h => k^(f h)) := by
  apply (a.pow k).mono
  intro h
  rw [←pow_mul,mul_comm,pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

theorem Rate.log_of_exp (a : Rate μ d (fun h => 2^(f h))) : Rate μ d f :=
  a.mono fun _ => Nat.lt_two_pow_self.le

theorem Rate.poly (a : Rate μ d f) (p : Poly f g) : Rate μ d g := by
  obtain ⟨k,s⟩ := p
  exact ((a.add (.const 2)).pow k).mono s

theorem Rate.bits_le (a : Rate μ d f) (s : ∀ h, bits (g h) ≤ f h) : Rate μ (d+1) g :=
  succ.mpr (a.mono s)

theorem Rate.linear (a : Cost 0 f) : ∃ K : ℕ, ∀ h, f h ≤ 2^(K*(logStar h+1)) := by
  obtain ⟨k,t⟩ := zero.mp a
  refine ⟨2*k,fun h => (t h).trans ?_⟩
  have p := power_le (Nat.zero_le (logStar h))
  have b : scale h+2 ≤ 2^(2*(logStar h+1)) := by
    unfold scale
    apply le_trans _ (power_le (show logStar h+2 ≤ 2*(logStar h+1) by omega))
    rw [pow_add]
    omega
  apply (Nat.pow_le_pow_left b k).trans_eq
  rw [←pow_mul]
  congr 1
  ring

end
end Voronoi.Tier
