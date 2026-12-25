import Voronoi.TwinPaths.Windows

/-!
# Adding a window at one end
-/

namespace Voronoi.TwinPaths

open Finset Agreement Synchrony
open scoped Classical
noncomputable section

variable {a b c d i j k l r s t u n m h p q H K M N : ℕ}
variable {f g x y : ℕ → ℕ} {R S : ℕ → ℕ → Prop}

theorem Select.extend (d : Select n k (fun i j => R (f i) (f j))) (p : Rising n f)
    (q : ∀ i < n, f i < m) (x : a < b) (y : b < m) (w : R a b)
    (side : (∀ i < n, b < f i) ∨ (∀ i < n, f i < a)) : Select m (k+1) R := by
  obtain ⟨u,v,c,t⟩ := d
  let l := fun i => f (u i)
  let r := fun i => f (v i)
  have old (i) : l i < r i ∧ r i < m ∧ R (l i) (r i) :=
    ⟨p _ _ (c i).1 (c i).2.1,q _ (c i).2.1,(c i).2.2⟩
  have sep (i j) (h : i < j) : r i < l j :=
    p _ _ (t i j h) ((c j).1.trans (c j).2.1)
  rcases side with s|s
  · refine ⟨Fin.cons a l,Fin.cons b r,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simp only [Fin.cons_zero]; exact ⟨x,y,w⟩
      | succ i => simpa only [Fin.cons_succ] using old i
    intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [Fin.cons_zero,Fin.cons_succ] <;>
      try exact False.elim (not_lt.mpr (Fin.zero_le _) h)
    · exact s _ ((c _).1.trans (c _).2.1)
    exact sep _ _ (Fin.succ_lt_succ_iff.mp h)
  refine ⟨Fin.snoc l a,Fin.snoc r b,?_,?_⟩
  · intro i
    cases i using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact ⟨x,y,w⟩
    | cast i => simpa only [Fin.snoc_castSucc] using old i
  intro i j h
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp only [Fin.snoc_last,Fin.snoc_castSucc] <;>
    try exact False.elim (not_lt.mpr (Fin.le_last _) h)
  · exact s _ (c _).2.1
  exact sep _ _ (Fin.castSucc_lt_castSucc_iff.mp h)

end
end Voronoi.TwinPaths
