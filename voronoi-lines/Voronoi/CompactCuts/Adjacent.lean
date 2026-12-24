import Voronoi.CompactCuts.Gaps

/-!
# There are at most as many reported scales as proposals
-/

namespace Voronoi.CompactCuts

open Finset Agreement Repetition Synchrony
open scoped Classical
noncomputable section

variable {a b c d i j k l m n p q r s t h M : ℕ} {A B : Finset ℕ}

theorem adjacent (a : i ∈ A) (b : j ∈ A) (p : Divide i j k) :
    ∃ y ∈ A, index (previous A y) y = k := by
  let t := mid k (row k i)
  have f : i ≤ t := p.2.1
  have g : t < j := by unfold t; rw [p.1]; exact p.2.2
  let S := A.filter (fun y => t < y)
  have e : j ∈ S := mem_filter.mpr ⟨b,g⟩
  let y := S.min' ⟨j,e⟩
  have u : y ∈ S := min'_mem S _
  obtain ⟨l,r⟩ := mem_filter.mp u
  have high : y ≤ j := min'_le S j e
  obtain ⟨m,d,h⟩ := prev a (f.trans_lt r)
  have low : previous A y ≤ t :=
    le_of_not_gt fun x => h.not_ge (min'_le S _ (mem_filter.mpr ⟨m,x⟩))
  have z := p.same d (h.le.trans high) le_rfl
  have w := p.same (d.trans h.le) high le_rfl
  refine ⟨y,l,unique (divides h) ⟨z.symm.trans w,?_,?_⟩⟩
  · rw [←z]; exact low
  · rw [←w]; exact r

theorem scales (A : Finset ℕ) : (indices A).card ≤ A.card := by
  have h : indices A ⊆ A.image (fun y => index (previous A y) y) := by
    intro k b
    obtain ⟨i,s,x⟩ := mem_biUnion.mp b
    obtain ⟨j,t,rfl⟩ := mem_image.mp x
    apply mem_image.mpr
    by_cases v : i < j
    · exact adjacent s t (divides v)
    have u : A.Nonempty := ⟨i,s⟩
    exact ⟨A.min' u,min'_mem _ u,(lowest u).trans (none (not_lt.mp v)).symm⟩
  exact (card_le_card h).trans card_image_le

end
end Voronoi.CompactCuts
