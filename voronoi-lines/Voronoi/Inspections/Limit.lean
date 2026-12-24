import Voronoi.Inspections.Example
import Voronoi.CompactCuts.Uniform

/-!
# Necessary and sufficient lengths up to a small loss in tower height
-/

namespace Voronoi.Inspections

open Finset Schedules
open scoped Classical
noncomputable section

variable {A F X Y : Type} {m i j n t B M r d s : ℕ}
variable {p : Plan A F m} {u v w : A × F}

open Towers

theorem allows (p r : ℕ) (ps : s ≤ p) (e : logStar p + 5 + r ≤ s) :
    growth (2^(2^p+2)) r * 2^r ≤ tower s := by
  have large : 2 ≤ 2^p := (show 2 ≤ 2^1 by decide).trans (power_le (by omega))
  let q := 2^p+2
  have g : q ≤ 2^(p+1) := by unfold q; rw [Nat.pow_succ']; omega
  have k := (height_mono g).trans ((height_exp _).trans (Nat.add_le_add_right (height_succ p) 1))
  have a : r ≤ q+1 := by
    have := Nat.lt_two_pow_self (n:=p)
    unfold q
    omega
  have h : logStar q + 3 + r ≤ s := by omega
  exact fits q r a h

theorem required (p : ℕ) (ps : s ≤ p) (b : B ≤ 2^2^p)
    (l : Rule n (tower s) B) :
    2^(s - logStar p - 5) ≤ n+1 := by
  let r := s - logStar p - 5
  by_cases z : r = 0
  · rw [show s - logStar p - 5 = 0 from z,pow_zero]
    omega
  have a : logStar p + 5 + r ≤ s := by unfold r at z ⊢; omega
  by_contra! u
  have d := obstruction (Nat.pow_pos (by decide)) r u (allows p r ps a) l
  rw [pow_add,show (2:ℕ)^2 = 4 by decide] at d
  have pos : 0 < (2:ℕ)^2^p := Nat.pow_pos (by decide)
  omega

theorem possible (s : ℕ) :
    Rule (Agreement.length s) (tower s) ((4*Agreement.length s)^s*3) := by
  obtain ⟨C,u,h⟩ := CompactCuts.uniform (tower s)
  rw [exact_height] at u h
  have z (Z : Finset ℕ) (p : ListAt (Agreement.length s) (tower s) Z) :
      (C Z).card ≤ (4*Agreement.length s)^s*3 :=
    (u Z).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ p.1) _))
  refine ⟨C,C,z,z,?_⟩
  intro Z W a b f g l
  refine h Z W f g ?_ l
  intro i r
  have m := l i r
  split at m
  · exact a.2 _ m
  · exact b.2 _ m

end
end Voronoi.Inspections
