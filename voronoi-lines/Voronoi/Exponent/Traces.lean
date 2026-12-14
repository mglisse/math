import Voronoi.Exponent.Powers

/-!
# Ancestors, expenses and storage on an actual partition tree

Represent the tree by the node of each mark at each depth. Different
pairs can stop at different depths and pay for different steps, but
all use the same path for a fixed mark. A mark that has already reached
a leaf may keep its address at all greater depths.
-/

namespace Voronoi.Exponent.Count

open Finset
open scoped Classical

variable {ι ν α : Type*} [DecidableEq ν] {h t d : ℕ}

/-- Deeper addresses refine the earlier partition on the marks. -/
structure Traces (ι ν : Type*) where
  node : ℕ → ι → ν
  earlier : ∀ {i j : ι} {t d : ℕ}, t ≤ d → node d i = node d j → node t i = node t j
  root : ν
  start : ∀ i, node 0 i = root

namespace Traces

variable (T : Traces ι ν)

def atDepth (t : ℕ) (i : ι) := (t,T.node t i)

noncomputable def ancestors (M : Finset ι) (h : ℕ) (v : ℕ × ν) :=
  (range (h+1)).biUnion fun t =>
    ((M.filter fun i => T.atDepth v.1 i = v).image (T.atDepth (min t v.1)))

theorem ancestor {M : Finset ι} {i : ι} (hi : i ∈ M) (early : t ≤ d) (depth : d ≤ h) :
    T.atDepth t i ∈ T.ancestors M h (T.atDepth d i) := by
  refine mem_biUnion.mpr ⟨t,mem_range.mpr (by omega),mem_image.mpr ⟨i,
    mem_filter.mpr ⟨hi,rfl⟩,?_⟩⟩
  change T.atDepth (min t d) i = _
  rw [min_eq_left early]

theorem ancestor_bound (M : Finset ι) (h : ℕ) (v : ℕ × ν) :
    (T.ancestors M h v).card ≤ h+1 := by
  unfold ancestors
  refine (Storage.union_card_le _ _ (B:=1) ?_).trans (by simp)
  intro t _
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have eq := ((mem_filter.mp hi).2).trans (mem_filter.mp hj).2.symm
  exact Prod.ext rfl (T.earlier (min_le_right _ _) (congrArg Prod.snd eq))

/-- The copy to which the occurrence is routed is the pair itself
tagged with its node at its stopping depth. -/
def located (stop : ι → ℕ) (e : α × α) (i : ι) : Copy (ℕ × ν) α :=
  (T.atDepth (stop i) i,e)

end Traces

namespace Step

/-- Count the expensive steps still to be taken before stopping. -/
noncomputable def remaining (expensive : ℕ → ι → Prop) (stop : ι → ℕ) (t : ℕ) (i : ι) :=
  ((Ico t (stop i)).filter fun k => expensive k i).card

variable {stop : ι → ℕ} {expensive : ℕ → ι → Prop} {i : ι}

theorem cost (later : t < stop i) :
    remaining expensive stop t i = remaining expensive stop (t+1) i +
      if expensive t i then 1 else 0 := by
  have eq : Ico t (stop i) = insert t (Ico (t+1) (stop i)) := by
    ext x
    simp only [mem_Ico,mem_insert]
    omega
  unfold remaining
  rw [eq,filter_insert]
  split <;> simp_all

theorem ordinary (later : t < stop i) :
    remaining expensive stop (t+1) i ≤ remaining expensive stop t i := by
  rw [cost later]
  omega

theorem paid (later : t < stop i) (p : expensive t i) :
    remaining expensive stop (t+1) i < remaining expensive stop t i := by
  rw [cost later,if_pos p]
  omega

end Step

end Voronoi.Exponent.Count
