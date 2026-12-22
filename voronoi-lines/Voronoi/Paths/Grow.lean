import Voronoi.Guard.Count

/-!
# Keep a ball and discard the next layer
-/

namespace Voronoi.Paths

open Finset
open scoped Classical
noncomputable section

variable {n m : ℕ}
variable {α : Type} {G : α → α → α → Prop} {A₀ : Finset α} {x₀ y₀ : α}

/-- Reachability in at most n moves. The first parameter of G is
held fixed, so the step test may depend on the starting point. -/
inductive Reach (G : α → α → α → Prop) (x : α) : ℕ → α → Prop
  | start (n) : Reach G x n x
  | step {n y z} : Reach G x n y → G x y z → Reach G x (n+1) z

theorem Reach.one (h : Reach G x₀ n y₀) : Reach G x₀ (n+1) y₀ := by
  induction h with
  | start => exact .start _
  | step _ e ih => exact .step ih e

theorem Reach.more (h : Reach G x₀ n y₀) (l : n ≤ m) : Reach G x₀ m y₀ := by
  induction l with
  | refl => exact h
  | step _ ih => exact ih.one

private theorem layer (G : α → α → α → Prop) (h : A₀.card < 2^n) (x : x₀ ∈ A₀) :
    ∃ B C : Finset α, x₀ ∈ B ∧ B ⊆ C ∧ C ⊆ A₀ ∧ C.card ≤ 2*B.card ∧
      (∀ y ∈ B, Reach G x₀ n y) ∧ (∀ y ∈ B, ∀ z ∈ A₀, G x₀ y z → z ∈ C) := by
  let U := fun k => A₀.filter (Reach G x₀ k)
  have a : ∃ k < n, (U (k+1)).card ≤ 2*(U k).card := by
    by_contra! deny
    have d (k) (l : k ≤ n) : 2^k ≤ (U k).card := by
      induction k with
      | zero => exact card_pos.mpr ⟨x₀,mem_filter.mpr ⟨x,.start 0⟩⟩
      | succ k ih =>
        rw [pow_succ']
        exact (Nat.mul_le_mul_left 2 (ih (by omega))).trans (deny k l).le
    exact h.not_ge ((d n le_rfl).trans (card_le_card (filter_subset _ _)))
  obtain ⟨k,l,sz⟩ := a
  refine ⟨U k,U (k+1),mem_filter.mpr ⟨x,.start k⟩,?_,filter_subset _ _,sz,?_,?_⟩
  · intro y m
    obtain ⟨d,r⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨d,r.one⟩
  · intro y m
    exact Reach.more (mem_filter.mp m).2 l.le
  intro y m z v r
  exact mem_filter.mpr ⟨v,.step (mem_filter.mp m).2 r⟩

/-- At least half the points can be assigned a root reached in at
most n steps. Unequal root weights force a failed step from the
point assigned to the heavier root. -/
theorem grow (G : α → α → α → Prop) (w : α → ℝ) (h : A₀.card < 2^n) :
    ∃ (I : Finset α) (r : α → α), I ⊆ A₀ ∧ A₀.card ≤ 2*I.card ∧
      (∀ x ∈ I, r x ∈ A₀ ∧ Reach G (r x) n x) ∧
      (∀ x ∈ I, ∀ y ∈ I, w (r y) < w (r x) → ¬G (r x) x y) := by
  induction A₀ using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|u
    · exact ⟨∅,id,by simp⟩
    obtain ⟨x,m,top⟩ := exists_max_image A w u
    obtain ⟨B,C,b,bc,ca,cost,p,t⟩ := layer G h m
    have sub : A \ C ⊂ A := ⟨sdiff_subset,fun e => (mem_sdiff.mp (e m)).2 (bc b)⟩
    obtain ⟨I,r,i,l,k,f⟩ := ih _ sub ((card_le_card sdiff_subset).trans_lt h)
    have no (y) (v : y ∈ I) : y ∉ B := fun z => (mem_sdiff.mp (i v)).2 (bc z)
    refine ⟨B ∪ I,fun y => if y ∈ B then x else r y,
      union_subset (bc.trans ca) (i.trans sdiff_subset),?_,?_,?_⟩
    · have dis : Disjoint B I := disjoint_left.mpr fun _ a v => no _ v a
      rw [card_union_of_disjoint dis]
      rw [card_sdiff_of_subset ca] at l
      omega
    · intro y v
      dsimp only
      rcases mem_union.mp v with z|z
      · rw [if_pos z]
        exact ⟨m,p _ z⟩
      rw [if_neg (no _ z)]
      exact ⟨(mem_sdiff.mp (k _ z).1).1,(k _ z).2⟩
    intro y v z e
    dsimp only
    rcases mem_union.mp v with d|d <;> rcases mem_union.mp e with a|a
    · simp [d,a]
    · rw [if_pos d]
      exact fun _ adj => (mem_sdiff.mp (i a)).2 (t _ d _ (mem_sdiff.mp (i a)).1 adj)
    · rw [if_neg (no _ d),if_pos a]
      exact fun t => (t.not_ge (top _ (mem_sdiff.mp (k _ d).1).1)).elim
    rw [if_neg (no _ d),if_neg (no _ a)]
    exact f _ d _ a

end
end Voronoi.Paths

