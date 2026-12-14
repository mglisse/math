import Voronoi.Short.Dependence
import Voronoi.Orders.Count
import Voronoi.Orders.Density
import Voronoi.Exponent.Samples

/-!
# Isolating the price of repetitions from the geometric argument
-/

namespace Voronoi.Short

open Rate Finset Exponent Exponent.Count Nearest Budget Orders
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t r d n m k b h q j a L : ℕ}
variable {f g l : ℕ → ℕ}
variable {K H p ξ C c η δ M R : ℝ} {D : ℕ}

def price (b h : ℕ) := Nat.find (show ∃ X, Timeline.Estimate b (2^h) X X from
  ⟨2^h,Timeline.short _ _ _⟩)

theorem valid (b h : ℕ) : Timeline.Estimate b (2^h) (price b h) (price b h) :=
  Nat.find_spec (show ∃ X, Timeline.Estimate b (2^h) X X from ⟨2^h,Timeline.short _ _ _⟩)

/-- A fixed expression in constants, the logarithm and the optimal
repetition prices. This lets two independent estimates for the price
feed into the same geometric proof. -/
inductive Slow : (ℕ → ℕ) → Prop
  | const (a : ℕ) : Slow (fun _ => a)
  | log : Slow (Nat.log 2)
  | repeatPrice (b : ℕ) : Slow (price b)
  | add {f g} (hf : Slow f) (hg : Slow g) : Slow (fun h => f h + g h)
  | mul {f g} (hf : Slow f) (hg : Slow g) : Slow (fun h => f h * g h)
  | mono {f g} (hf : Slow f) (p : ∀ h, g h ≤ f h) : Slow g

theorem slow (b : ℕ) : Slow (price b) := Slow.repeatPrice b

namespace Slow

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

theorem Slow.levels : Slow Budget.levels := by
  refine ((log.mul (const 4)).add (const 5)).mono ?_
  intro h
  have d := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) h).le 4
  rw [← pow_mul] at d
  have u := (Nat.log_mono_right d).trans_eq (Nat.log_pow (by decide) _)
  unfold Budget.levels
  omega

/-- For every positive integer j a linear bound in s works all the way
up to s^j. The logarithm of its coefficient grows at most polynomially in j.
In applications the argument of f is logarithmic. -/
def Admissible (f : ℕ → ℕ) :=
  ∃ C : ℕ → ℕ, Expo C ∧
  ∀ j : ℕ, 1 ≤ j → ∀ h s : ℕ, 1 ≤ s → h ≤ s^j → f h ≤ C j*s

namespace Admissible

theorem at_power (hf : Admissible f) (j : ℕ) (p : 1 ≤ j) :
    ∃ C : ℕ, ∀ h s : ℕ, 1 ≤ s → h ≤ s^j → f h ≤ C*s := by
  obtain ⟨_,_,a⟩ := hf
  exact ⟨_,a j p⟩

theorem mono (hf : Admissible f) (p : ∀ h, g h ≤ f h) : Admissible g := by
  obtain ⟨C,c,w⟩ := hf
  exact ⟨C,c,fun j hj h s hs l => (p h).trans (w j hj h s hs l)⟩

theorem const (a : ℕ) : Admissible (fun _ => a) :=
  ⟨_,Expo.const a,fun _ _ _ _ p _ => Nat.le_mul_of_pos_right _ p⟩

theorem add (hf : Admissible f) (hg : Admissible g) : Admissible (fun h => f h + g h) := by
  obtain ⟨C,a,c⟩ := hf
  obtain ⟨D,b,d⟩ := hg
  exact ⟨_,a.add b,fun j hj h s hs l =>
    (Nat.add_le_add (c j hj h s hs l) (d j hj h s hs l)).trans_eq (add_mul (C j) (D j) s).symm⟩

theorem mul (hf : Admissible f) (hg : Admissible g) : Admissible (fun h => f h * g h) := by
  obtain ⟨C,a,c⟩ := hf
  obtain ⟨D,b,d⟩ := hg
  have two := (Poly.const 2).mul Poly.var
  refine ⟨_,((a.comp two).mul (b.comp two)).mul (Expo.const 4),?_⟩
  intro j hj h s hs l
  obtain ⟨r,pr,x,y⟩ := Timeline.power_cover (by decide : 0 < 2) hs
  have sm : h ≤ r^(2*j) := by rw [pow_mul]; exact l.trans (Nat.pow_le_pow_left x _)
  have pj : 1 ≤ 2*j := by omega
  calc
    _ ≤ C (2*j)*r*(D (2*j)*r) := Nat.mul_le_mul (c _ pj h r pr sm) (d _ pj h r pr sm)
    _ = C (2*j)*D (2*j)*r^2 := by ring
    _ ≤ _ := (Nat.mul_le_mul_left (C (2*j)*D (2*j)) y).trans_eq (by ring)

end Admissible

theorem Slow.family (hf : Slow f) : Admissible f := by
  induction hf with
  | const k => exact Admissible.const k
  | add _ _ h g => exact h.add g
  | mul _ _ h g => exact h.mul g
  | mono _ p h => exact h.mono p
  | repeatPrice b =>
    refine ⟨_,Timeline.factor_expo b,?_⟩
    intro j hj h s hs l
    exact Nat.find_min' _ (Timeline.Estimate.larger ((Timeline.estimate_at b j hj).2 s hs)
      (Nat.pow_le_pow_right (by decide) l) le_rfl le_rfl)
  | log =>
    refine ⟨_,Poly.var.expo,?_⟩
    intro j _ h s _ l
    have b := l.trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=s)).le j)
    rw [← pow_mul,mul_comm s] at b
    exact (Nat.log_mono_right b).trans_eq (Nat.log_pow (by decide) _)

theorem Slow.at_power (hf : Slow f) (j : ℕ) (p : 1 ≤ j) :
    ∃ C : ℕ, ∀ h s : ℕ, 1 ≤ s → h ≤ s^j → f h ≤ C*s :=
  hf.family.at_power j p

end
end Voronoi.Short
