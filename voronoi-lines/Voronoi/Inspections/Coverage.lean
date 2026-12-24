import Voronoi.Inspections.Billing
import Mathlib.Data.Finset.Card

/-!
# Summing acyclic subgraphs over common proposals
-/

namespace Voronoi.Inspections

open Finset Schedules
open scoped Classical
noncomputable section

variable {A F X Y : Type} {m i j n t B M r d s : ℕ}
variable {p : Plan A F m} {u v w : A × F}

variable [Fintype X] [Fintype Y]

theorem cover {E : X → Y → Prop} (G : ℕ → X → Y → Prop) (h : ∀ t, Forest (G t))
    (C : X → Finset ℕ) (D : Y → Finset ℕ)
    (b : ∀ x, (C x).card ≤ B) (d : ∀ y, (D y).card ≤ B)
    (p : ∀ x y, E x y → ∃ t ∈ C x, t ∈ D y ∧ G t x y) :
    size E univ univ ≤ Fintype.card X * B + Fintype.card Y * B := by
  let T := univ.biUnion C
  have line (x : X) : (univ.filter (E x)).card ≤
      ∑ t ∈ T, if t ∈ C x then ((atTime D t).filter (G t x)).card else 0 := by
    let K := fun t => (atTime D t).filter (G t x)
    have sub : univ.filter (E x) ⊆ (T.filter (fun t => t ∈ C x)).biUnion K := by
      intro y a
      obtain ⟨t,r,l,w⟩ := p x y (mem_filter.mp a).2
      have m : t ∈ T := mem_biUnion.mpr ⟨x,mem_univ _,r⟩
      exact mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨m,r⟩,
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,l⟩,w⟩⟩
    rw [← sum_filter]
    exact (card_le_card sub).trans card_biUnion_le
  have q := sum_le_sum (s:=univ) (fun x _ => line x)
  rw [sum_comm (s:=univ) (t:=T)] at q
  refine q.trans ?_
  simp_rw [← sum_filter]
  refine (sum_le_sum (s:=T) (fun t _ => charges (h t) C D t)).trans ?_
  rw [sum_add_distrib]
  exact Nat.add_le_add (bills _ _ b) (bills _ _ d)

end
end Voronoi.Inspections
