import Voronoi.LastLeaf.Order

/-!
# Events from distinct leaves at the far endpoint
-/

namespace Voronoi.LastLeaf

open Finset Timeline Endpoint Joint Menu Tickets Lookup Deadline
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h M : ℕ}
variable {u : ι → ℕ} {i j w : ι} {f : Family u α β}
variable {d : α → Bool} {v : α} {a : Bool} {e : β}

variable {last : ι → ι} {color : ι → κ}

variable {y : ι → ℕ} {far : α → Bool}
variable [Fintype ι] [LinearOrder ι]
variable {P : α → Finset (Date y)} {A : β → Finset ι}

theorem at_slot (s : Layout f y) (v : α) (t : Date y) :
    ∃ B : Finset ι, B.card ≤ 2 ∧
      ∀ i j, vertex f true i = v → vertex f true j = v →
      y i < y j → day y i ≤ t → t ≤ day y j →
      ∃ k ∈ B, f.coord (fun _ => false) v i ≤ f.coord (fun _ => false) v k ∧ f.coord (fun _ => false) v k ≤ f.coord (fun _ => false) v j := by
  let L := univ.filter fun k => vertex f true k = v ∧ day y k ≤ t
  let R := univ.filter fun k => vertex f true k = v ∧ t ≤ day y k
  by_cases e : L.Nonempty ∧ R.Nonempty
  · obtain ⟨x,m,h⟩ := exists_max_image L (f.coord (fun _ => false) v) e.1
    obtain ⟨z₀,n,g⟩ := exists_min_image R (f.coord (fun _ => false) v) e.2
    refine ⟨{x,z₀},(card_insert_le _ _).trans (by simp),?_⟩
    intro i j a b r l k
    rcases k.eq_or_lt with z|z
    · obtain ⟨_,u',q⟩ := mem_filter.mp n
      have m : y i < y z₀ := day_lt.mp ((day_lt.mpr r).trans_le (z.ge.trans q))
      have c := s.far i z₀ (a.trans u'.symm) m
      dsimp only at c
      rw [a] at c
      exact ⟨z₀,by simp,c.le,g j (mem_filter.mpr ⟨mem_univ _,b,k⟩)⟩
    obtain ⟨_,u',q⟩ := mem_filter.mp m
    have r' : y x < y j := day_lt.mp (q.trans_lt z)
    have c := s.far x j (u'.trans b.symm) r'
    dsimp only at c
    rw [u'] at c
    exact ⟨x,by simp,h i (mem_filter.mpr ⟨mem_univ _,a,l⟩),c.le⟩
  refine ⟨∅,by simp,?_⟩
  intro i j a b _ l k
  exact (e ⟨⟨i,mem_filter.mpr ⟨mem_univ _,a,l⟩⟩,⟨j,mem_filter.mpr ⟨mem_univ _,b,k⟩⟩⟩).elim

theorem slot_events [Fintype α] (s : Layout f y)
    (P : α → Finset (Date y)) :
    ∃ Q : α → Finset ι, weight Q ≤ 2 * weight P ∧
    ∀ v i j, vertex f true i = v → vertex f true j = v →
      y i < y j → Inside P v i j →
      ∃ k ∈ Q v, f.coord (fun _ => false) v i ≤ f.coord (fun _ => false) v k ∧ f.coord (fun _ => false) v k ≤ f.coord (fun _ => false) v j := by
  choose B size h using at_slot s
  refine ⟨fun x => (P x).biUnion (B x),?_,?_⟩
  · unfold weight
    rw [mul_sum]
    refine sum_le_sum fun x _ => card_biUnion_le.trans ?_
    exact (sum_le_sum (fun t (_ : t ∈ P x) => size x t)).trans_eq (by simp [mul_comm])
  · rintro x i j a b l ⟨t,m,r,q⟩
    obtain ⟨k,y,w,z⟩ := h x t i j a b l r q
    exact ⟨k,mem_biUnion.mpr ⟨_,m,y⟩,w,z⟩

end
end Voronoi.LastLeaf
