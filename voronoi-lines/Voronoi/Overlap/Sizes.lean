import Voronoi.Overlap.Jumps

/-!
# Doubly exponential classes for relative overlap lengths
-/

namespace Voronoi.Log.Cut.Overlap

open Finset Exponent Exponent.Count
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}

/-- The gap parameter h is logarithmic in the number of cuts.
This second logarithm is the cost of the new comparison. -/
abbrev Band (h : ℕ) := Fin (Nat.log 2 h + 1)

abbrev Group (h : ℕ) := (Bool × Bool) ⊕ (Band h × Bool)

def level (i : ℕ) := 2 ^ (2^i : ℕ)

def close (s d : ℕ) (p : Bool) :=
  if p then 2*d ≤ s ∧ s < 4*d else s < 2*d

def far (s t d R : ℕ) (p : Bool) :=
  R^2 * d ≤ s ∧ s < R^4 * d ∧ (if p then R*d ≤ t else t < R*d)

def sizes (g : Group h) (s t d : ℕ) :=
  match g with
  | .inl p => close s d p.1 ∧ close t d p.2
  | .inr p => far s t d (level p.1.val) p.2

theorem level_step (i : ℕ) : level (i+1)^2 = level i^4 := by
  unfold level
  rw [pow_succ 2 i,← pow_mul,← pow_mul,Nat.mul_assoc]

theorem close_exact (lt : s < 4*d) : close s d (decide (2*d ≤ s)) := by
  by_cases q : 2*d ≤ s <;> simp [close,q] <;> omega

theorem sizes_exist (small : s < 2^h) (le : t ≤ s) (pos : 0 < d) :
    ∃ g : Group h, sizes g s t d := by
  by_cases near : s < 4*d
  · exact ⟨.inl (_, _),close_exact near,close_exact (le.trans_lt near)⟩
  let W (a : ℕ) := level a ^ 2 * d ≤ s
  have bound {a} (w : W a) : a ≤ Nat.log 2 h := by
    have m : level a ≤ level a ^ 2 * d := by
      exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_mul_of_pos_right _ pos)
    have g : (2:ℕ) ^ (2 ^ a) < 2^h := m.trans_lt (w.trans_lt small)
    exact Nat.le_log_of_pow_le (by decide : 1 < 2)
      ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp g).le
  have first : W 0 := by simpa [W,level] using le_of_not_gt near
  let a := Nat.findGreatest W (Nat.log 2 h)
  have f : W a := Nat.findGreatest_spec (Nat.zero_le _) first
  have g : ¬ W (a+1) :=
    fun m => Nat.findGreatest_is_greatest (Nat.lt_succ_self a) (bound m) m
  unfold W at g
  rw [level_step] at g
  refine ⟨.inr (⟨a,Nat.lt_succ_of_le (bound f)⟩,decide (level a*d ≤ t)),f,lt_of_not_ge g,?_⟩
  change if decide (level a * d ≤ t) then level a*d ≤ t else t < level a*d
  simp only [decide_eq_true_eq]
  split <;> omega

variable {v w : α → β} {E F S T : Finset α} {i : ι} {U W : Finset ι}
variable {e f g a c : α} {z : α → ℝ} {M : Measure β h}
variable {i' j : β} {u : Group h}

def Classified (M : Measure β h) (i j : β) (g : Group h) :=
  Cross M i j ∧ sizes g (M.lsize i) (M.rsize j) (M.gap i j)

theorem Cross.assign (a : Cross M i' j) : ∃ g, Classified M i' j g := by
  obtain ⟨g,b⟩ := sizes_exist (M.cap i') a.longer a.pos
  exact ⟨g,a,b⟩

end
end Voronoi.Log.Cut.Overlap
