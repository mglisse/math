import Voronoi.Repetition.Bisection
import Voronoi.Exponent.Sparse

/-!
# Four alternating times suffice for two vertices to find a common cut
-/

namespace Voronoi.Synchrony

open Finset Repetition Exponent Exponent.Count
open scoped Classical
noncomputable section

variable {α β ι : Type} {a b c d e i j k l m n p q r s t h K D M : ℕ}
variable {A B : Finset ℕ}

/-- The two times are in a common row, on different sides of its midpoint. -/
def Divide (s t i : ℕ) :=
  row i s = row i t ∧ s ≤ mid i (row i s) ∧ mid i (row i t) < t

def index (s t : ℕ) :=
  if p : ∃ i, Divide s t i then p.choose else 0

theorem divides (u : s < t) : Divide s t (index s t) := by
  obtain ⟨i,_,v⟩ := bisect u le_rfl
  have p : ∃ i, Divide s t i := ⟨i,v⟩
  rw [index,dif_pos p]
  exact p.choose_spec

theorem same_block (p : s/2^i = t/2^i) (g : i ≤ j) :
    s/2^j = t/2^j := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le g
  rw [pow_add,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,p]

theorem Divide.ne (p : Divide s t i) (g : j ≤ i) : s/2^j ≠ t/2^j := by
  intro u
  have x := same_block u g
  have l := row_left rfl p.2.1
  have r := row_right rfl p.2.2
  rw [p.1] at l
  omega

theorem Divide.before (p : Divide s t i) (u : t < 2^h) (v : s < t) : i < h := by
  by_contra! h
  exact p.ne h (by rw [Nat.div_eq_of_lt u,Nat.div_eq_of_lt (v.trans u)])

theorem Divide.same (p : Divide s t i) (u : s ≤ b) (v : b ≤ t) (w : i ≤ j) :
    row j s = row j b := by
  have r := same_block (show s/2^(i+1) = t/2^(i+1) from p.1) (Nat.succ_le_succ w)
  change s/2^(j+1) = b/2^(j+1)
  exact le_antisymm (Nat.div_le_div_right u) ((Nat.div_le_div_right v).trans r.ge)

def boundaries (l r : ℕ) : Finset ℕ := {r*span l, (2*r+1)*2^l, (r+1)*span l}

theorem separate (p : a/2^l ≠ e/2^l) (u : a ≤ c) (v : c ≤ e) :
    ∃ t ∈ boundaries l (row l c), a < t ∧ t ≤ e := by
  let r := row l c
  have lo : r*span l ≤ c := row_low rfl
  have hi : c < (r+1)*span l := row_high rfl
  by_cases x : a < r*span l
  · exact ⟨_,mem_insert_self ..,x,lo.trans v⟩
  by_cases y : (r+1)*span l ≤ e
  · exact ⟨(r+1)*span l,by simp [boundaries,r],u.trans_lt hi,y⟩
  have s : row l a = r := by
    refine le_antisymm (Nat.div_le_div_right u) ?_
    exact (Nat.le_div_iff_mul_le (span_pos l)).mpr (not_lt.mp x)
  have t : row l e = r := by
    refine le_antisymm ?_ (Nat.div_le_div_right v)
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (span_pos l)).mpr (not_le.mp y))
  have A : a ≤ mid l r := by
    by_contra! h
    exact p ((row_right s h).trans (row_right t (h.trans_le (u.trans v))).symm)
  have E : mid l r < e := by
    by_contra! h
    exact p ((row_left s ((u.trans v).trans h)).trans (row_left t h).symm)
  refine ⟨(2*r+1)*2^l,by simp [boundaries,r],?_⟩
  unfold mid at A E
  have : 0 < (2*r+1)*2^l := by positivity
  omega

end
end Voronoi.Synchrony


