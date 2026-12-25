import Voronoi.RowMarks.Alternate

/-!
# Thinning a single list and keeping its two extreme offsets
-/

namespace Voronoi.RowMarks

open Finset
open scoped Classical
noncomputable section

variable {α β : Type} {S T E U W : Finset α} {l r : ℝ} {e f k : α} {p : α → ℝ}
variable {n m i j : ℕ} {a : ℕ → α}

namespace Lineup
variable (u : Lineup p U a)
include u

theorem used (h : i < amount U.card) : five a U.card i ⊆ U := by
  have t := reach h
  simp only [five,insert_subset_iff,singleton_subset_iff]
  exact ⟨u.mem _ (by omega),u.mem _ (by omega),u.mem _ (by omega),
    u.mem _ (by omega),u.mem _ (by omega)⟩

theorem marks (h : i < amount U.card) :
    Gap p (p (a 0)) (p (a (U.card-1))) (alternate a U.card) (a (slot i)) (five a U.card i) := by
  have t := reach h
  have j : 1 < slot i := by unfold slot; omega
  refine ⟨by simp [five],⟨a 0,by simp [five],rfl⟩,⟨a (U.card-1),by simp [five],rfl⟩,
    ⟨a 1,by simp [five],u.inc (by decide) (by omega),u.inc j (by omega)⟩,
    ⟨a (slot i+1),by simp [five],u.inc (Nat.lt_succ_self _) (by omega),
      u.inc t (by omega),?_⟩⟩
  exact fun _ m => u.later h m

end Lineup

theorem choose_marks (U : Finset α) (p : α → ℝ) (inj : Set.InjOn p U) :
    ∃ (l r : ℝ) (S : Finset α), S ⊆ U ∧ U.card ≤ 4 + 2*S.card ∧
      ∀ e ∈ S, ∃ W ⊆ U, W.card ≤ 5 ∧ Gap p l r S e W := by
  rcases U.eq_empty_or_nonempty with z|s
  · subst U
    exact ⟨0,0,∅,by simp⟩
  obtain ⟨a,g⟩ := lineup s inj
  refine ⟨p (a 0),p (a (U.card-1)),_,g.sub,by rw [g.number]; exact enough _,?_⟩
  intro e m
  obtain ⟨i,h,rfl⟩ := mem_alt.mp m
  exact ⟨_,g.used h,small ..,g.marks h⟩

end
end Voronoi.RowMarks
