import Voronoi.Merger.Centers

/-!
# Removing all eligible marks at the minimum scale
-/

namespace Voronoi.Merger

open Finset
open scoped Classical
noncomputable section


variable {ι β τ : Type} [LinearOrder τ] {I : Finset ι}
variable {D : ι → τ} {R : ι → ι → Prop} {u : ι → ι} {i j : ι}

theorem centers (I : Finset ι) (D : ι → τ) (p : ∀ i ∈ I, R i i) :
    ∃ u, Centers I D R u := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with l|m
    · exact ⟨id,by subst I; constructor <;> simp⟩
    obtain ⟨x,h,a⟩ := exists_min_image I D m
    let J := I.filter fun j => ¬ R x j
    have j : J ⊆ I := filter_subset ..
    have e : x ∉ J := fun z => (mem_filter.mp z).2 (p _ h)
    obtain ⟨u,v⟩ := ih J ⟨j,fun z => e (z h)⟩ (fun _ z => p _ (j z))
    let g i := if R x i then x else u i
    have w {i} (m : i ∈ I) (b : ¬ R x i) : i ∈ J := mem_filter.mpr ⟨m,b⟩
    have mem (i) (m : i ∈ I) : g i ∈ I := by
      unfold g
      split
      · exact h
      next b => exact j (v.mem _ (w m b))
    refine ⟨g,mem,?_,?_,?_,?_⟩
    · intro i mi
      by_cases b : R x i
      · simp only [g,if_pos b,if_pos (p _ h)]
      have y := w mi b
      simp only [g,if_neg b,if_neg (mem_filter.mp (v.mem _ y)).2,v.fixed _ y]
    · intro i mi
      unfold g
      split
      · exact a i mi
      next b => exact v.small _ (w mi b)
    · intro i mi
      unfold g
      split
      next b => exact b
      next b => exact v.cover _ (w mi b)
    intro i mi l ml d
    by_cases b : R x i
    · have y : ¬ R x l := fun z => d (by simp only [g,if_pos b,if_pos z])
      exact .inl ⟨by rw [show g i = x by exact if_pos b]; exact a _ (mem _ ml),
        by rw [show g i = x by exact if_pos b]; exact y⟩
    by_cases z : R x l
    · exact .inr ⟨by rw [show g l = x by exact if_pos z]; exact a _ (mem _ mi),
        by rw [show g l = x by exact if_pos z]; exact b⟩
    simp only [g,if_neg b,if_neg z] at d ⊢
    exact v.misses (w mi b) (w ml z) d

end
end Voronoi.Merger
