import Voronoi.Inspections.Limit

/-!
# Local order with every globally ordered subgraph acyclic
-/

namespace Voronoi.Inspections

open Finset Schedules
open scoped Classical
noncomputable section

variable {A F X Y : Type} {m i j n t B M r d s : ℕ}
variable {p : Plan A F m} {u v w : A × F}

variable [Fintype X]

/-- Neighboring edges respect the order. The stronger last condition
even bounds all edges whose visits straddle a single common time. -/
structure Local (m d M : ℕ) (E : X → X → Prop) (time : X → ℕ → ℕ) : Prop where
  positive : 0 < Fintype.card X
  total : size E univ univ = Fintype.card X * d
  cap : ∀ v i, time v i ≤ M
  sep : ∀ u v w i j, E u v → E u w → i < j → j < m → time v i < time w j
  sparse : ∀ t, Forest fun u v => E u v ∧ time v 0 ≤ t ∧ t ≤ time v (m-1)

theorem Local.ordered {E G : X → X → Prop} {time : X → ℕ → ℕ}
    (h : Local m d M E time) (sub : ∀ u v, G u v → E u v)
    (a : i < j) (b : j < m)
    (l : ∀ u v x y, G u v → G x y → time v i ≤ time y j) :
    (graph G).IsAcyclic := by
  let T := univ.filter (fun v => ∃ u, G u v)
  rcases T.eq_empty_or_nonempty with z|s
  · have g (u v) (p : G u v) : v ∈ T := mem_filter.mpr ⟨mem_univ _,u,p⟩
    exact (sparse_of_left (fun u v _ p _ => False.elim
      (notMem_empty _ (z ▸ g u v p : v ∈ (∅ : Finset X))))).acyclic
  obtain ⟨v,f,k⟩ := exists_max_image T (fun x => time x i) s
  obtain ⟨u,p⟩ := (mem_filter.mp f).2
  refine ((h.sparse (time v i)).mono ?_).acyclic
  intro x y g
  have t := sub x y g
  have left : time y 0 ≤ time y i := by
    rcases Nat.eq_zero_or_pos i with rfl|e
    · exact le_rfl
    exact (h.sep _ _ _ _ _ t t e (a.trans b)).le
  have right : time y j ≤ time y (m-1) := by
    rcases eq_or_lt_of_le (by omega : j ≤ m-1) with rfl|e
    · exact le_rfl
    exact (h.sep _ _ _ _ _ t t e (by omega)).le
  exact ⟨t,left.trans (k y (mem_filter.mpr ⟨mem_univ _,x,g⟩)),(l u v x y p g).trans right⟩

end
end Voronoi.Inspections
