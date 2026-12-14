import Voronoi.Levels.Ordinary

/-!
# The sum over ordinary minima
-/

namespace Voronoi.Levels

open Exponent Exponent.Nearest Arbitrary Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v o : R3} {t r s : ℝ} {a b d m n G : ℕ}

variable {C : Cell L} {A : Finset (Cell L)}

open Draw
variable [Fintype α] [Nonempty α]
  (c : Allowance (Fintype.card α) d G) (lines : Distinct L) (few : FewMin d)

include c few lines in
theorem retained (h : ∀ C ∈ A, Ordinary o C ∧ (active o C).card < 2*b ∧
    (V ∩ active o C).card = 3) : A.card ≤ (2*d^10*G) * b * V.card^2 := by
  let f (C : Cell L) := V ∩ active o C
  have g : (A.image f).card ≤ G*V.card^2 := by
    refine GenericCost.triples (L:=L) c.generic (card_le_univ V) ?_
    intro U m
    obtain ⟨C,mc,rfl⟩ := mem_image.mp m
    have e : Exact L (active o C) (base o C) := exact_winners _ _
    exact ⟨_,_,e,⟨(h C mc).2.2,sub_ties e.tied inter_subset_right,
      (h C mc).1.diff.mono inter_subset_right⟩,rfl⟩
  have one (U) (m : U ∈ A.image f) :
      (A.filter fun C => f C = U).card ≤ d^10 * (2*b) := by
    obtain ⟨C,mc,rfl⟩ := mem_image.mp m
    let B := A.filter fun D => f D = f C
    have u : (B.image (base o)).card ≤ d := by
      apply few L (f C) (h C mc).2.2.le o
      intro _ a
      obtain ⟨D,t,rfl⟩ := mem_image.mp a
      obtain ⟨r,s⟩ := mem_filter.mp t
      apply (h D r).1.low _ _ (h C mc).2.2
      change f C ⊆ active o D
      rw [← s]
      exact inter_subset_right
    have a (x) (t : x ∈ B.image (base o)) :
        (B.filter fun D => base o D = x).card ≤ d^9*(2*b) := by
      obtain ⟨D,j,rfl⟩ := mem_image.mp t
      refine le_trans (b:=d^9*mult L (base o D))
        (Cell.approaching c lines ?_) (Nat.mul_le_mul_left _ (h D (mem_filter.mp j).1).2.1.le)
      intro E l
      rw [← (mem_filter.mp l).2]
      exact (bottom o _).1
    exact ((pay_image (base o) a).trans (Nat.mul_le_mul_right _ u)).trans_eq (by ring)
  exact ((pay_image f one).trans (Nat.mul_le_mul_right _ g)).trans_eq (by ring)

include c few lines in
theorem ordinary_bin (p : 0 < b) (l : b ≤ Fintype.card α)
    (h : ∀ C ∈ A, Ordinary o C)
    (s : ∀ C ∈ A, b ≤ (active o C).card ∧ (active o C).card < 2*b) :
    A.card * b ≤ d^11 * (G * (Fintype.card α)^2) := by
  let ok (C : Cell L) (f : α → Color b) := (kept Finset.univ f ∩ active o C).card = 3
  have trials : Trials A (active o) 0 ok := by
    refine ⟨p,by decide,s,?_⟩
    intro C m
    refine test_three (Finset.Subset.refl _) (h C m).many (by omega) ?_
    intro U _ n f e
    unfold ok
    rw [intersect (subset_univ _),e,n]
  have cost (f : α → Color b) : (hits A ok f).card ≤
      (2*d^10*G) * b * (kept Finset.univ f).card^2 := by
    refine retained (o:=o) c lines few ?_
    intro C m
    obtain ⟨q,u⟩ := mem_hits.mp m
    exact ⟨h C q,(s C q).2,u⟩
  have z := trials.quadratic (V:=Finset.univ) (by rwa [card_univ]) cost
  rw [card_univ,pow_zero,mul_one] at z
  have g : A.card*b ≤ 644*factor*(d^10*G*(Fintype.card α)^2) := by
    apply Nat.le_of_mul_le_mul_right _ p
    exact (le_of_eq (by ring : _ = A.card*b^2)).trans (z.trans_eq (by ring))
  exact g.trans ((Nat.mul_le_mul_right _ (c.sample (by decide))).trans_eq (by ring))

include c few lines in
theorem ordinary_count (h : ∀ C ∈ A, Ordinary o C) :
    A.card ≤ d^12 * (G * (Fintype.card α)^2) := by
  have range (C) (m : C ∈ A) : 0 < (active o C).card ∧ (active o C).card ≤ Fintype.card α :=
    ⟨lt_of_lt_of_le (by decide) (h C m).many,card_le_univ _⟩
  have g := geometric_bins (size:=fun C => (active o C).card) range
    (fun b p l _ sub => ordinary_bin c lines few p l (fun C m => h C (sub m)))
  exact g.trans ((Nat.mul_le_mul_right _ ((by decide : 2 ≤ 100).trans c.base)).trans_eq (by ring))

end Voronoi.Levels
