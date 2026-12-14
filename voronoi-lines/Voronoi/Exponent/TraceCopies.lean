import Voronoi.Exponent.Traces

/-!
# From local branching information to the copies of a pair

Only the children containing a still active occurrence matter.
Ordinary nodes need no estimate on the total number of children.
The extra unit of budget allows ordinary steps even after the last
expensive one.
-/

namespace Voronoi.Exponent.Count

open Finset
open scoped Classical

variable {ι ν α : Type*} [DecidableEq α] [DecidableEq ν] {h t d r B R : ℕ}
variable {T : Traces ι ν} {M : Finset ι} {stop : ι → ℕ} {paid : ℕ → ι → Prop}

/-- At any node all the next addresses of the active marks lie
either in a small set or in a paid set with a charge on the path. -/
def Branches (T : Traces ι ν) (M : Finset ι) (stop : ι → ℕ)
    (paid : ℕ → ι → Prop) (B R : ℕ) : Prop :=
  ∀ (t : ℕ) (v : ν), ∃ L H : Finset ν, L.card ≤ R ∧ H.card ≤ B ∧
    ∀ i ∈ M, t < stop i → T.node t i = v →
      T.node (t+1) i ∈ L ∨ (T.node (t+1) i ∈ H ∧ paid t i)

theorem Branches.copies (br : Branches T M stop paid B R) (pos : 0 < B)
    (e : α × α) (h r t : ℕ) (v : ν)
    (S : Finset ι) (sub : S ⊆ M)
    (atNode : ∀ i ∈ S, T.node t i = v)
    (level : ∀ i ∈ S, t ≤ stop i ∧ stop i ≤ t+h)
    (budget : ∀ i ∈ S, Step.remaining paid stop t i ≤ r) :
    Storage.Replicates B R h (r+1) (S.image (T.located stop e)) := by
  induction h generalizing t v r S with
  | zero =>
    apply Storage.Replicates.stop
    have only : S.image (T.located stop e) ⊆ {((t,v),e)} := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have st : stop i = t := by have := level i hi; omega
      simp only [mem_singleton,Traces.located,Traces.atDepth,st,atNode i hi]
    exact (card_le_card only).trans (card_singleton _).le
  | succ h ih =>
    obtain ⟨L,H,cl,ch,pass⟩ := br t v
    let child (u : ν) := S.filter fun i => t < stop i ∧ T.node (t+1) i = u
    let costly (u : ν) := (child u).filter fun i => paid t i
    let F (A : Finset ι) := A.image (T.located stop e)
    refine Storage.Replicates.split {((t,v),e)} (L.image fun u => F (child u))
      (H.image fun u => F (costly u)) ?_ (by simpa) (card_image_le.trans cl)
        (card_image_le.trans ch) ?_ ?_
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      rcases (level i hi).1.eq_or_lt with st|st
      · exact mem_union_left _ (mem_union_left _
          (by simp only [mem_singleton,Traces.located,Traces.atDepth,← st,atNode i hi]))
      have a : i ∈ child (T.node (t+1) i) := mem_filter.mpr ⟨hi,st,rfl⟩
      rcases pass i (sub hi) st (atNode i hi) with b|⟨b,p⟩
      · exact mem_union_left _ (mem_union_right _
          (mem_biUnion.mpr ⟨_,mem_image_of_mem _ b,mem_image_of_mem _ a⟩))
      · have d : i ∈ costly (T.node (t+1) i) := mem_filter.mpr ⟨a,p⟩
        exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_image_of_mem _ b,mem_image_of_mem _ d⟩)
    · intro U hU
      obtain ⟨u,_,rfl⟩ := mem_image.mp hU
      refine ih r (t+1) u (child u) ((filter_subset _ _).trans sub)
        (fun i hi => (mem_filter.mp hi).2.2) ?_ ?_
      · intro i hi
        obtain ⟨iS,st,_⟩ := mem_filter.mp hi
        have := level i iS
        omega
      · intro i hi
        obtain ⟨iS,st,_⟩ := mem_filter.mp hi
        exact (Step.ordinary st).trans (budget i iS)
    · intro U hU
      obtain ⟨u,_,rfl⟩ := mem_image.mp hU
      have less (i : ι) (hi : i ∈ costly u) : Step.remaining paid stop (t+1) i < r := by
        obtain ⟨a,p⟩ := mem_filter.mp hi
        obtain ⟨iS,st,_⟩ := mem_filter.mp a
        exact (Step.paid st p).trans_le (budget i iS)
      cases r with
      | zero =>
        have empty : costly u = ∅ := eq_empty_iff_forall_notMem.mpr
          (fun i hi => (Nat.not_lt_zero _) (less i hi))
        exact Storage.Replicates.stop (by simp [F,empty])
      | succ r =>
        refine ih r (t+1) u (costly u) ((filter_subset _ _).trans ((filter_subset _ _).trans sub))
          (fun i hi => (mem_filter.mp (mem_filter.mp hi).1).2.2) ?_
          (fun i hi => Nat.le_of_lt_succ (less i hi))
        intro i hi
        obtain ⟨iS,st,_⟩ := mem_filter.mp (mem_filter.mp hi).1
        have := level i iS
        omega

theorem Branches.root (br : Branches T M stop paid B R) (pos : 0 < B) (e : α × α)
    (level : ∀ i ∈ M, stop i ≤ h)
    (budget : ∀ i ∈ M, Step.remaining paid stop 0 i ≤ r) :
    Storage.Replicates B R h (r+1) (M.image (T.located stop e)) :=
  br.copies pos e h r 0 T.root M (Subset.refl _) (fun i _ => T.start i)
    (fun i hi => ⟨Nat.zero_le _,by simpa using level i hi⟩) budget

end Voronoi.Exponent.Count
