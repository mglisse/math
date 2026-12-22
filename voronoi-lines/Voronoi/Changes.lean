import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Real.Archimedean
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# An interior time of first contact from a change of strict minimum
-/

namespace Voronoi

open Set
open scoped Classical

variable {α : Type} [Fintype α] {i l : α} {a b : ℝ}

theorem switch_zero {f : α → ℝ → ℝ} (ord : a < b) (ne : l ≠ i)
    (ct : ∀ k, ContinuousOn (f k) (Icc a b))
    (start : ∀ k, k ≠ i → 0 < f k a) (finish : f l b < 0) :
    ∃ z ∈ Ioo a b, ∃ k ≠ i, f k z = 0 ∧ ∀ h ≠ i, 0 ≤ f h z := by
  let s := Finset.univ.erase i
  have mem (k) : k ∈ s ↔ k ≠ i := by simp [s]
  have h : s.Nonempty := ⟨l,(mem l).mpr ne⟩
  have c := ContinuousOn.finset_inf'_apply (f:=f) h (fun k _ => ct k)
  obtain ⟨z,hz,val⟩ := intermediate_value_Ioo' ord.le c (show (0:ℝ) ∈ _ from
    ⟨lt_of_le_of_lt (Finset.inf'_le _ ((mem l).mpr ne)) finish,
     (Finset.lt_inf'_iff h).mpr (fun k hk => start k ((mem k).mp hk))⟩)
  obtain ⟨k,hk,e⟩ := Finset.exists_mem_eq_inf' h (fun j => f j z)
  refine ⟨z,hz,k,(mem k).mp hk,e.symm.trans val,fun j hj => ?_⟩
  exact val.ge.trans (Finset.inf'_le _ ((mem j).mpr hj))

end Voronoi
