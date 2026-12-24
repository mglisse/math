import Voronoi.Tier.Exponential

/-!
# Arguments which change the tower height by at most a constant
-/

namespace Voronoi.Tier

open Finset Towers Ledger
open scoped Classical
noncomputable section

variable {a b k n d i j m r s h t : ℕ} {f g x y z : ℕ → ℕ}
open Repetition (bits bits_large)
open Agreement (steps)

def Room (f : ℕ → ℕ) := ∃ k : ℕ, ∀ h, f h ≤ tower (logStar h+k)

namespace Room

theorem var : Room (fun h => h) := ⟨0,Towers.ceil⟩

theorem mono (a : Room f) (s : ∀ h, g h ≤ f h) : Room g := by
  obtain ⟨k,t⟩ := a
  exact ⟨k,fun h => (s h).trans (t h)⟩

theorem const (b : ℕ) : Room (fun _ => b) :=
  ⟨b,fun _ => (Nat.le_add_left _ _).trans (dominated _).le⟩

theorem both (a : Room f) (b : Room g) : ∃ k, ∀ h,
    f h ≤ tower (logStar h + k) ∧ g h ≤ tower (logStar h + k) := by
  obtain ⟨k,t⟩ := a
  obtain ⟨j,s⟩ := b
  exact ⟨k+j,fun h => ⟨(t h).trans (strict.monotone (by omega)),
    (s h).trans (strict.monotone (by omega))⟩⟩

theorem add (a : Room f) (b : Room g) : Room (fun h => f h+g h) := by
  obtain ⟨k,t⟩ := a.both b
  refine ⟨k+1,fun h => ?_⟩
  rw [←add_assoc,rise]
  apply le_trans _ (twice_le_pow _)
  rw [two_mul]
  exact Nat.add_le_add (t h).1 (t h).2

theorem exp (a : Room f) : Room (fun h => 2^(f h)) := by
  obtain ⟨k,t⟩ := a
  exact ⟨k+1,fun h => by rw [←add_assoc,rise]; exact power_le (t h)⟩

theorem mul (a : Room f) (b : Room g) : Room (fun h => f h*g h) :=
  (a.add b).exp.mono fun _ => by
    rw [pow_add]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le

theorem power (a : Room f) (b : Room g) : Room (fun h => f h ^ g h) :=
  (a.mul b).exp.mono fun h => by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

end Room

end
end Voronoi.Tier
