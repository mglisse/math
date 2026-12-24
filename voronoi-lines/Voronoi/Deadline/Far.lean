import Voronoi.Deadline.Short

/-!
# Events at the far vertex in either order
-/

namespace Voronoi.Deadline

open Finset Timeline Endpoint Joint Menu Tickets Lookup
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h M : ℕ}
variable {u : ι → ℕ} {i j w : ι} {f : Family u α β}
variable {d : α → Bool} {v : α} {a : Bool} {e : β}

variable {last : ι → ι} {color : ι → κ}

variable [Fintype ι] [LinearOrder ι]
variable {P : α → Finset (Date u)} {A : β → Finset ι}

theorem at_date (s : Schedule f last) (d : α → Bool) (v : α) (t : Date u) :
    ∃ B : Finset ι, B.card ≤ 2 ∧
      ∀ i j, vertex f true i = v → vertex f true j = v →
      u i < u j → day u i ≤ t → t ≤ day u j →
      ∃ k ∈ B, f.coord d v i ≤ f.coord d v k ∧ f.coord d v k ≤ f.coord d v j := by
  let L := univ.filter fun k => vertex f true k = v ∧ day u k ≤ t
  let R := univ.filter fun k => vertex f true k = v ∧ t ≤ day u k
  by_cases e : L.Nonempty ∧ R.Nonempty
  · obtain ⟨x,m,h⟩ := exists_max_image L (f.coord d v) e.1
    obtain ⟨y,n,g⟩ := exists_min_image R (f.coord d v) e.2
    refine ⟨{x,y},(card_insert_le _ _).trans (by simp),?_⟩
    intro i j a b r l k
    rcases k.eq_or_lt with z|z
    · obtain ⟨_,u',q⟩ := mem_filter.mp n
      have m : u i < u y := day_lt.mp ((day_lt.mpr r).trans_le (z.ge.trans q))
      have c := s.far i y (a.trans u'.symm) m.le
      rw [a] at c
      exact ⟨y,by simp,(Lookup.before c m d).le,g j (mem_filter.mpr ⟨mem_univ _,b,k⟩)⟩
    obtain ⟨_,u',q⟩ := mem_filter.mp m
    have r' : u x < u j := day_lt.mp (q.trans_lt z)
    have c := s.far x j (u'.trans b.symm) r'.le
    rw [u'] at c
    exact ⟨x,by simp,h i (mem_filter.mpr ⟨mem_univ _,a,l⟩),(Lookup.before c r' d).le⟩
  refine ⟨∅,by simp,?_⟩
  intro i j a b _ l k
  exact (e ⟨⟨i,mem_filter.mpr ⟨mem_univ _,a,l⟩⟩,⟨j,mem_filter.mpr ⟨mem_univ _,b,k⟩⟩⟩).elim

theorem far_events [Fintype α] (s : Schedule f last) (d : α → Bool)
    (P : α → Finset (Date u)) :
    ∃ Q : α → Finset ι, weight Q ≤ 2 * weight P ∧
    ∀ v i j, vertex f true i = v → vertex f true j = v →
      u i < u j → Inside P v i j →
      ∃ k ∈ Q v, f.coord d v i ≤ f.coord d v k ∧ f.coord d v k ≤ f.coord d v j := by
  choose B size h using at_date s d
  refine ⟨fun x => (P x).biUnion (B x),?_,?_⟩
  · unfold weight
    rw [mul_sum]
    refine sum_le_sum fun x _ => card_biUnion_le.trans ?_
    exact (sum_le_sum (fun t (_ : t ∈ P x) => size x t)).trans_eq (by simp [mul_comm])
  · rintro x i j a b l ⟨t,m,r,q⟩
    obtain ⟨k,y,w,z⟩ := h x t i j a b l r q
    exact ⟨k,mem_biUnion.mpr ⟨_,m,y⟩,w,z⟩

end
end Voronoi.Deadline
