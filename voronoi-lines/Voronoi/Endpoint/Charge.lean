import Voronoi.Endpoint.Permits

/-!
# Paying once per word available at a vertex
-/

namespace Voronoi.Endpoint

open Finset Timeline
open scoped Classical
noncomputable section

variable {α β ν : Type} {h b k n C D i j t r : ℕ}
variable {S T U V : Finset ν} {P Q : Finset ℕ}
variable {events : α → Finset ℕ} {f : ν → α × α} {d : ν → ℕ} {w : ν → β}
variable {e : α × α} {u v : ν}

variable [Fintype α] [DecidableEq β] {H : Finset (α × α)}

theorem charge (Q : α → Finset β) (R : α × α → β → Prop)
    (p : ∀ e ∈ H, ∃ t ∈ Q e.1, t ∈ Q e.2 ∧ R e t)
    (lim : ∀ t, ∀ U ⊆ H, (∀ e ∈ U, R e t) → Cheap U C) :
    H.card ≤ C*∑ x, (Q x).card := by
  let T := univ.biUnion Q
  let E := fun t => H.filter fun e => t ∈ Q e.1 ∧ t ∈ Q e.2 ∧ R e t
  have sub : H ⊆ T.biUnion E := by
    intro e h
    obtain ⟨t,a,b,d⟩ := p _ h
    exact mem_biUnion.mpr ⟨t,mem_biUnion.mpr ⟨e.1,mem_univ _,a⟩,
      mem_filter.mpr ⟨h,a,b,d⟩⟩
  have cost (t) : (E t).card ≤ C*∑ x, if t ∈ Q x then 1 else 0 := by
    have a := lim t (E t) (filter_subset _ _) (fun _ m => (mem_filter.mp m).2.2.2)
    apply le_trans _ (a (fun x => if t ∈ Q x then 1 else 0))
    conv_lhs => rw [← mul_one (E t).card,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro e h
    obtain ⟨_,x,y,_⟩ := mem_filter.mp h
    simp [x,y]
  refine ((card_le_card sub).trans card_biUnion_le).trans
    ((sum_le_sum (fun t _ => cost t)).trans ?_)
  rw [← mul_sum,sum_comm]
  apply Nat.mul_le_mul_left
  refine sum_le_sum (fun x _ => ?_)
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  exact card_le_card fun _ h => (mem_filter.mp h).2

end
end Voronoi.Endpoint
