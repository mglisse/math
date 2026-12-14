import Voronoi.Incidence.LabelTriples

/-!
# The sum of the numbers of labels of all features
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n G : ℕ}


variable [Fintype α] [Nonempty α]
variable (c : Allowance (Fintype.card α) d G) (lines : Distinct L)

include c lines in
theorem Entry.count {A : Finset (Entry L)} (h : ∀ a ∈ A, a.snd ∈ a.fst.labels) :
    A.card ≤ d^14 * transferCost (Fintype.card α) G := by
  let n := Fintype.card α
  let W := transferCost n G
  have v : A.card ≤ d^13*W*2 + (d^12*W + d^9*W) := by
    refine split_count (P:=fun a => a.fst.labels.card ≤ 2) (Q:=fun a => 3 ≤ a.fst.labels.card)
      (fun a _ => by omega) ?_ ?_
    · intro B s q
      refine (pay_image Sigma.fst ?_).trans (Nat.mul_le_mul_right _
        ((Finset.card_le_univ _).trans (reduce c lines)))
      intro C m
      obtain ⟨a,u,rfl⟩ := mem_image.mp m
      apply le_trans _ (q a u)
      apply one_feature (C:=a.fst)
      intro b r
      obtain ⟨k,e⟩ := mem_filter.mp r
      exact ⟨e,by rw [← e]; exact h b (s k)⟩
    · intro B s q
      have cases (a) (ha : a ∈ B) : a.fst.Kept ∨ ∃ x, a.fst.Charged x := by
        have b := q a ha
        rcases a.fst.classification with p | ⟨p,_⟩ | r
        · omega
        · omega
        · exact r
      exact split_count cases (fun _ u f => (kept_size c fun a m =>
        ⟨h a (s (u m)),q a (u m),f a m⟩).trans (Nat.mul_le_mul_left _ (cost_le n G)))
        (fun _ u f => charged c lines fun a m => ⟨h a (s (u m)),q a (u m),f a m⟩)
  have f : d^13*2 + (d^12 + d^9) ≤ d^14 := by
    nlinarith only [Nat.pow_le_pow_right c.pos (by decide : 12 ≤ 13),
      Nat.pow_le_pow_right c.pos (by decide : 9 ≤ 13),
      Nat.mul_le_mul_right (d^13) (show 4 ≤ d from (by decide : 4 ≤ 100).trans c.base)]
  exact v.trans (by nlinarith only [Nat.mul_le_mul_right W f])

include c lines in
theorem weight_total : (∑ C : Cell L, C.labels.card) ≤ d^14 * transferCost (Fintype.card α) G := by
  have f := Entry.count c lines (A:=Finset.univ.sigma fun C : Cell L => C.labels)
    (fun _ h => (mem_sigma.mp h).2)
  rwa [card_sigma] at f

end Voronoi.Arbitrary
