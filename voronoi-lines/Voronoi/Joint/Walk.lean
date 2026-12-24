import Voronoi.Joint.Order

/-!
# Locating reference leaves from distances
-/

namespace Voronoi.Joint

open Finset Timeline Endpoint Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h : ℕ}
variable {u : ι → ℕ} {i j w : ι}

namespace Tree

variable [Fintype ι] [LinearOrder ι]
variable (f : Tree u) (d : Bool)

omit [Fintype ι] [LinearOrder ι] in
theorem different (e : f.room t i ≠ f.room t j) :
    ∃ k ≤ t, (∀ s < k, f.room s i = f.room s j) ∧ f.room k i ≠ f.room k j := by
  let q : ∃ k, f.room k i ≠ f.room k j := ⟨t,e⟩
  exact ⟨Nat.find q,Nat.find_min' q e,fun _ l => not_not.mp (Nat.find_min q l),
    Nat.find_spec q⟩

theorem distant (a : t ≤ u i) (b : t ≤ u j) (e : f.room t i ≠ f.room t j) :
    90 * step ι t ≤ dist (f.pos d i) (f.pos d j) := by
  obtain ⟨k,l,m,n⟩ := f.different e
  have ne : label d (f.room k i) ≠ label d (f.room k j) :=
    fun r => n (label_inj d r)
  apply le_trans (mul_le_mul_of_nonneg_left (smaller ι l) (by norm_num : (0:ℝ) ≤ 90))
  rw [Real.dist_eq]
  rcases ne.lt_or_gt with h|h
  · rw [abs_sub_comm]
    exact (f.branch d (l.trans a) (l.trans b) m h).trans (le_abs_self _)
  · exact (f.branch d (l.trans b) (l.trans a) (fun s r => (m s r).symm) h).trans
      (le_abs_self _)

theorem future (a : t ≤ u i)
    (close : dist (f.pos d i) (f.pos d j) ≤ 10 * step ι t) :
    t ≤ u j ∧ f.room t i = f.room t j := by
  have b : t ≤ u j := by
    by_contra! h
    have le := much_smaller ι h
    have g := h.trans_le a
    by_cases q : f.room (u j) j = f.room (u j) i
    · have l := (f.descent d g q).1
      rw [Real.dist_eq] at close
      linarith only [le,l,(le_abs_self _).trans close,step_pos ι t]
    · have l := f.distant d le_rfl g.le q
      rw [dist_comm] at l
      linarith only [le,l,close,step_pos ι t]
  refine ⟨b,by_contradiction fun e => ?_⟩
  linarith only [close,f.distant d a b e,step_pos ι t]

theorem injective : Function.Injective (f.pos d) := by
  intro i j eq
  have zero : dist (f.pos d i) (f.pos d j) = 0 := dist_eq_zero.mpr eq
  obtain ⟨a,s⟩ := f.future (i:=i) (j:=j) d le_rfl
    (zero.trans_le (mul_nonneg (by norm_num) (step_pos ι _).le))
  have b := (f.future (i:=j) (j:=i) d le_rfl ((dist_comm ..).trans_le
    (zero.trans_le (mul_nonneg (by norm_num) (step_pos ι _).le)))).1
  have r := a.antisymm b
  rcases lt_trichotomy i j with l|l|l
  · exact ((f.one_leaf d r s l).ne eq).elim
  · exact l
  · rw [r] at s
    exact ((f.one_leaf d r.symm s.symm l).ne eq.symm).elim

theorem apart (a : u i ≠ u j) (same : f.room (min (u i) (u j)) i =
    f.room (min (u i) (u j)) j) :
    dist (f.pos d i) (f.pos d j) ∈ Set.Icc (step ι (min (u i) (u j))/2)
      (2 * step ι (min (u i) (u j))) := by
  rw [Real.dist_eq]
  rcases a.lt_or_gt with h|h
  · rw [min_eq_left h.le] at same ⊢
    rw [abs_sub_comm,abs_of_pos (sub_pos.mpr (f.precedes d h same))]
    exact f.descent d h same
  · rw [min_eq_right h.le] at same ⊢
    rw [abs_of_pos (sub_pos.mpr (f.precedes d h same.symm))]
    exact f.descent d h same.symm

end Tree

end
end Voronoi.Joint
