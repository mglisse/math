import Voronoi.Levels.Window

/-!
# Only the two ends of a feasible interval can have active comparisons
-/

namespace Voronoi.Levels

open Exponent Exponent.Nearest Arbitrary Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v o : R3} {t r s : ℝ} {a b d m n G : ℕ}

variable {f g : R3 → ℝ} {u w : R3} {P : Finset R3}

variable {G : α → R3 → ℝ} {K : Finset α}

def Boundary (G : α → R3 → ℝ) (K : Finset α) (y : R3) :=
  (∀ i ∈ K, 0 ≤ G i y) ∧ ∃ i ∈ K, G i y = 0

theorem boundary_bound (c : ∀ i ∈ K, Nonempty (Box o x f (G i)))
    (d : ∀ i ∈ K, Continuous (G i)) :
    ∃ V ∈ 𝓝 x, ∀ b t : ℝ, ∀ A : Finset R3, (∀ a ∈ A, a ∈ V ∧ f a = b ∧
        H o a = t ∧ Boundary G K a) → A.card ≤ 2 := by
  by_cases ne : K.Nonempty
  · obtain ⟨i,m⟩ := ne
    obtain ⟨q⟩ := c i m
    let B (i : ↥K) := Classical.choice (c i i.property)
    choose U near inj using fun i => (B i).injective
    let W := {z | ∀ i, z ∈ U i}
    have p : W ∈ 𝓝 x := eventually_all.mpr fun i => eventually_mem_set.mpr (near i)
    obtain ⟨V,h,j⟩ := q.window p
    refine ⟨V,h,?_⟩
    intro b t A e
    by_cases non : A.Nonempty
    · obtain ⟨y,hy⟩ := non
      obtain ⟨l,r,Y,k,cy,v,atY⟩ := j b t y (e y hy).1 (e y hy).2.1 (e y hy).2.2.1
      have u (a) (ha : a ∈ A) := atY a (e a ha).1 (e a ha).2.1 (e a ha).2.2.1
      obtain ⟨s,hs,min⟩ := A.exists_min_image (G i) ⟨y,hy⟩
      obtain ⟨w,hw,max⟩ := A.exists_max_image (G i) ⟨y,hy⟩
      refine (Finset.card_le_card (t:={s,w}) ?_).trans Finset.card_le_two
      intro a ha
      obtain ⟨j,hj,ej⟩ := (e a ha).2.2.2.2
      have inc : Set.InjOn (G j ∘ Y) (Set.Icc l r) := by
        intro z mz p mp same
        have h₁ := (v z mz).2
        have h₂ := (v p mp).2
        have eq : Y z = Y p := by
          refine inj ⟨j,hj⟩ ((v z mz).1 _) ((v p mp).1 _) (Prod.ext ?_ (Prod.ext ?_ same))
          · exact (congrArg Prod.fst h₁).trans (congrArg Prod.fst h₂).symm
          · exact (congrArg (fun b : Z => b.2.1) h₁).trans (congrArg (fun b : Z => b.2.1) h₂).symm
        rw [eq] at h₁
        exact congrArg (fun b : Z => b.2.2) (h₁.symm.trans h₂)
      rcases ((d _ hj).comp_continuousOn cy).strictMonoOn_of_injOn_Icc' k inc with mono|anti
      · have val : G i s = G i a := by
          rcases (min a ha).eq_or_lt with r|r
          · exact r
          have low := mono (u s hs).1 (u a ha).1 r
          rw [Function.comp_apply,Function.comp_apply,(u s hs).2,(u a ha).2,ej] at low
          exact (low.not_ge ((e s hs).2.2.2.1 _ hj)).elim
        exact mem_insert.mpr (.inl ((u a ha).2.symm.trans (by rw [← val,(u s hs).2])))
      · have val : G i a = G i w := by
          rcases (max a ha).eq_or_lt with r|r
          · exact r
          have low := anti (u a ha).1 (u w hw).1 r
          rw [Function.comp_apply,Function.comp_apply,(u w hw).2,(u a ha).2,ej] at low
          exact (low.not_ge ((e w hw).2.2.2.1 _ hj)).elim
        exact mem_insert.mpr (.inr (mem_singleton.mpr
          ((u a ha).2.symm.trans (by rw [val,(u w hw).2]))))
    · simp [Finset.not_nonempty_iff_eq_empty.mp non]
  · refine ⟨Set.univ,univ_mem,?_⟩
    intro b t A e
    have q : ¬ A.Nonempty := by
      rintro ⟨a,m⟩
      obtain ⟨j,k,_⟩ := (e a m).2.2.2.2
      exact ne ⟨j,k⟩
    simp [Finset.not_nonempty_iff_eq_empty.mp q]

end Voronoi.Levels
