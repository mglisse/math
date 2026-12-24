import Voronoi.Tier.Endpoint

/-!
# Bounds with one absolute coefficient
-/

namespace Voronoi.Tier

open Finset Towers Ledger
open scoped Classical
noncomputable section

variable {a b k n d i j m r s h t : ℕ} {f g x y z : ℕ → ℕ}
open Repetition (bits bits_large)
open Agreement (steps)

theorem Rate.double (a : Cost 1 f) : ∃ K : ℕ, ∀ h, f h ≤ 2^2^(K*(logStar h+1)) := by
  obtain ⟨K,t⟩ := (succ.mp a).linear
  exact ⟨K,fun h => (bits_large _).le.trans (power_le (t h))⟩

theorem Rate.triple (a : Cost 2 f) : ∃ K : ℕ, ∀ h, f h ≤ 2^2^2^(K*(logStar h+1)) := by
  obtain ⟨K,t⟩ := (succ.mp (succ.mp a)).linear
  exact ⟨K,fun h => Staircase.double_exp (t h)⟩

theorem Rate.envelope (a : Cost 2 f) :
    ∃ g : ℕ → ℕ, Cost 2 g ∧ Monotone g ∧ ∀ h, f h ≤ g h := by
  obtain ⟨K,t⟩ := a.triple
  refine ⟨fun h => 2^2^2^(K*(logStar h+1)), ?_, ?_, t⟩
  · have s : Cost 0 (fun h => 2^(K*(logStar h+1))) := by
      simp only [mul_comm K, pow_mul, pow_succ]
      exact (first.mul (.const 2)).pow K
    exact (s.exp 2).exp 2
  · intro i j m
    exact power_le (power_le (power_le (Nat.mul_le_mul_left K
      (Nat.add_le_add_right (height_mono m) 1))))

theorem Rate.two (a : Rate .height 2 f) :
    ∃ k : ℕ, ∀ h, f h ≤ 2^2^((logStar h+2)^k) := by
  obtain ⟨k,t⟩ := zero.mp (succ.mp (succ.mp a))
  exact ⟨k,fun h => Staircase.double_exp (t h)⟩

theorem Rate.majorize (a : Rate .height 2 f) :
    ∃ g : ℕ → ℕ, Rate .height 2 g ∧ Monotone g ∧ ∀ h, f h ≤ g h := by
  obtain ⟨k,t⟩ := a.two
  exact ⟨fun h => 2^2^((logStar h+2)^k), ((((height .height).add (.const 2)).pow k).exp 2).exp 2,
    fun _ _ h => power_le (power_le (Nat.pow_le_pow_left (Nat.add_le_add_right
      (height_mono h) 2) _)), t⟩

end
end Voronoi.Tier
