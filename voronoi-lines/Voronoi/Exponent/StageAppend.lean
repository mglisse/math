import Voronoi.Exponent.Stages

/-!
# Branching and charge under concatenation

Depth and the number of paid steps add. The local bounds B and R
do not increase.
-/

namespace Voronoi.Exponent.Count.Stage

open Finset
open scoped Classical

variable {ι ν μ : Type*} [DecidableEq ν] {p : Traces ι ν} {q : ν → Traces ι μ}
variable {A : Finset ι} {B R b c h k : ℕ}

variable (s : Stage p A h B R b) (w : ∀ v, Stage (q v) (s.reach v) k B R c)

theorem sum_cost {i : ι} (hi : i ∈ A) :
    Step.remaining (s.payment w) (s.combined w) 0 i ≤ b+c := by
  let L := (Ico 0 (s.stop i)).filter fun t => s.paid t i
  let t := w (p.node h i)
  let H := (Ico 0 (t.stop i)).filter fun d => t.paid d i
  let S := (Ico 0 (s.combined w i)).filter fun d => s.payment w d i
  have first : ∀ d ∈ S, d < h → d ∈ L := by
    intro d hd le
    obtain ⟨a,g⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _,s.early w le (mem_Ico.mp a).2⟩,
      by simpa only [payment,if_pos le] using g⟩
  have cnt : L.card ≤ b := s.cost i hi
  change S.card ≤ _
  by_cases next : s.stop i = h
  · have cnt' : H.card ≤ c := t.cost i (s.mem_reach.mpr ⟨hi,next,rfl⟩)
    have sub : S ⊆ L ∪ H.image (fun d => h+d) := by
      intro d hd
      rcases lt_or_ge d h with early|late
      · exact mem_union_left _ (first d hd early)
      obtain ⟨a,g⟩ := mem_filter.mp hd
      exact mem_union_right _ (mem_image.mpr ⟨d-h,mem_filter.mpr
        ⟨mem_Ico.mpr ⟨Nat.zero_le _,(s.late w hi late (mem_Ico.mp a).2).2⟩,
          by simpa only [payment,if_neg late.not_gt,t] using g⟩,Nat.add_sub_of_le late⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add cnt (card_image_le.trans cnt')))
  · have sub : S ⊆ L := by
      intro d hd
      apply first d hd
      have g := (mem_Ico.mp (mem_filter.mp hd).1).2
      rw [combined,if_neg next] at g
      exact g.trans_le (s.depth i hi)
    exact (card_le_card sub).trans (cnt.trans (Nat.le_add_right b c))

theorem combined_branches : Branches (p.append q h) A (s.combined w) (s.payment w) B R := by
  classical
  intro t v
  rcases lt_or_ge t h with before|after
  · obtain ⟨L,H,a,b,g⟩ := s.next t v.1
    let f := Traces.atFirst q h (t+1)
    refine ⟨L.image f,H.image f,card_image_le.trans a,card_image_le.trans b,?_⟩
    intro i hi pass eq
    rw [p.first q h before.le] at eq
    have old := g i hi (s.early w before pass) (congrArg Prod.fst eq)
    rw [p.first q h before,payment,if_pos before]
    exact old.imp (mem_image_of_mem f) (fun d => ⟨mem_image_of_mem f d.1,d.2⟩)
  · let u := v.2.getD (q v.1).root
    obtain ⟨L,H,a,b,g⟩ := (w v.1).next (t-h) u
    let f := fun y : μ => (v.1,some y)
    refine ⟨L.image f,H.image f,card_image_le.trans a,card_image_le.trans b,?_⟩
    intro i hi pass eq
    obtain ⟨e,late⟩ := s.late w hi after pass
    rw [p.second q h after] at eq
    have head : p.node h i = v.1 := congrArg Prod.fst eq
    have addr : (q v.1).node (t-h) i = u := by
      have r : some ((q (p.node h i)).node (t-h) i) = v.2 := congrArg Prod.snd eq
      unfold u
      rw [head] at r
      rw [← r,Option.getD_some]
    rw [head] at late
    have old := g i (s.mem_reach.mpr ⟨hi,e,head⟩) late addr
    rw [p.second q h (after.trans (Nat.le_succ t)),head,Nat.succ_sub after,
      payment,if_neg after.not_gt,head]
    exact old.imp (mem_image_of_mem f) (fun d => ⟨mem_image_of_mem f d.1,d.2⟩)

def append : Stage (p.append q h) A (h+k) B R (b+c) where
  stop := s.combined w
  paid := s.payment w
  depth := fun _ hi => s.length w hi
  cost := fun _ hi => s.sum_cost w hi
  next := s.combined_branches w

end Voronoi.Exponent.Count.Stage
