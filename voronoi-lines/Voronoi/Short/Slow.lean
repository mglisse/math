import Voronoi.Orders.Count
import Voronoi.Orders.Density
import Voronoi.Exponent.Samples

/-!
# Losses smaller than any fixed power of the argument
-/

namespace Voronoi.Short

open Finset Exponent Exponent.Count Nearest Budget Orders
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t r d n m k b h q j a L : ℕ}
variable {f g l : ℕ → ℕ}
variable {K H p ξ C c η δ M R : ℝ} {D : ℕ}

/-- For every positive integer j, a linear bound in s works all the
way up to s^j. In applications the argument of f is logarithmic. -/
def Slow (f : ℕ → ℕ) :=
  ∀ j : ℕ, 1 ≤ j → ∃ C : ℕ, ∀ h s : ℕ, 1 ≤ s → h ≤ s^j → f h ≤ C*s

namespace Slow

theorem mono (hf : Slow f) (p : ∀ h, g h ≤ f h) : Slow g := by
  intro j hj
  obtain ⟨C,c⟩ := hf _ hj
  exact ⟨C,fun h s hs l => (p h).trans (c h s hs l)⟩

theorem const (a : ℕ) : Slow (fun _ => a) :=
  fun _ _ => ⟨a,fun _ _ p _ => Nat.le_mul_of_pos_right _ p⟩

theorem add (hf : Slow f) (hg : Slow g) : Slow (fun h => f h + g h) := by
  intro j hj
  obtain ⟨C,c⟩ := hf _ hj
  obtain ⟨D,d⟩ := hg _ hj
  exact ⟨C+D,fun h s hs l => (Nat.add_le_add (c h s hs l) (d h s hs l)).trans_eq
    (add_mul C D s).symm⟩

theorem mul (hf : Slow f) (hg : Slow g) : Slow (fun h => f h * g h) := by
  intro j hj
  obtain ⟨C,c⟩ := hf (2*j) (by omega)
  obtain ⟨D,d⟩ := hg (2*j) (by omega)
  refine ⟨C*D*4,fun h s hs l => ?_⟩
  obtain ⟨r,pr,x,y⟩ := Timeline.power_cover (by decide : 0 < 2) hs
  have sm : h ≤ r^(2*j) := by rw [pow_mul]; exact l.trans (Nat.pow_le_pow_left x _)
  calc
    _ ≤ C*r*(D*r) := Nat.mul_le_mul (c h r pr sm) (d h r pr sm)
    _ = C*D*r^2 := by ring
    _ ≤ _ := (Nat.mul_le_mul_left (C*D) y).trans_eq (by ring)

theorem pow (hf : Slow f) (k : ℕ) : Slow (fun h => (f h)^k) := by
  induction k with
  | zero => simp only [pow_zero]; exact const 1
  | succ k ih => simp only [pow_succ]; exact ih.mul hf

theorem fee (hf : Slow f) : Slow (fun h => Orders.fee (f h)) := by
  have p := ((const 4).mul hf).add (const 4)
  exact ((const 16).mul hf).mul (((const 4).mul ((const 4).mul p)).pow 2)

theorem density (hf : Slow f) : Slow (fun h => Orders.density (f h)) :=
  (const 2).mul (hf.mul (const _))

end Slow

def price (b h : ℕ) := Nat.find (show ∃ X, Timeline.Estimate b (2^h) X X from
  ⟨2^h,Timeline.short _ _ _⟩)

theorem valid (b h : ℕ) : Timeline.Estimate b (2^h) (price b h) (price b h) :=
  Nat.find_spec (show ∃ X, Timeline.Estimate b (2^h) X X from ⟨2^h,Timeline.short _ _ _⟩)

theorem slow (b : ℕ) : Slow (price b) := by
  intro j hj
  obtain ⟨C,_,w⟩ := Timeline.estimate b j hj
  refine ⟨C,fun h s hs l => ?_⟩
  exact Nat.find_min' _ (Timeline.Estimate.larger (w s hs)
    (Nat.pow_le_pow_right (by decide) l) le_rfl le_rfl)

theorem Slow.log : Slow (Nat.log 2) := by
  intro j _
  refine ⟨j,fun h s _ l => ?_⟩
  have b := l.trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=s)).le j)
  rw [← pow_mul,mul_comm s] at b
  exact (Nat.log_mono_right b).trans_eq (Nat.log_pow (by decide) _)

theorem Slow.levels : Slow Budget.levels := by
  refine ((log.mul (const 4)).add (const 5)).mono ?_
  intro h
  have d := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) h).le 4
  rw [← pow_mul] at d
  have u := (Nat.log_mono_right d).trans_eq (Nat.log_pow (by decide) _)
  unfold Budget.levels
  omega

end
end Voronoi.Short
