import Voronoi.Arbitrary.Prices

/-!
# Near-quadratic bound for the features paid by triples
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n G : ℕ}

open Draw

namespace Cell

variable [Fintype α] {C : Cell L}

def Retained (C : Cell L) (V : Finset α) :=
  (V ∩ C.support).card = 3 ∧ V ∩ C.support ⊆ C.available

def passed (C : Cell L) (f : α → Color b) := C.Retained (kept Finset.univ f)

theorem Kept.test (h : Kept C) (b : ℕ) : Test C.support 0 (passed (b:=b) C) := by
  refine test_three C.available_sub h.source.1 h.source.2 ?_
  intro U sub n f e
  unfold passed Retained
  rw [intersect (subset_univ _),e]
  exact ⟨n,sub⟩

variable [Nonempty α] {β : Type} {E : β → Cell L} {B : Finset β}
variable (c : Allowance (Fintype.card α) d G) (pay : AtTop E B d)

include c pay in
theorem retained_bound
    (h : ∀ i ∈ B, Kept (E i) ∧ (E i).support.card < 2*b ∧ (E i).Retained V) :
    B.card ≤ (2*d^10*G) * b * V.card^2 := by
  let f (i) := V ∩ (E i).support
  have g : (B.image f).card ≤ G*V.card^2 := by
    refine GenericCost.triples (L:=L) c.generic (card_le_univ V) ?_
    intro U m
    obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    have q := (h i hi).2.2
    exact ⟨_,_,(E i).top.wins,(E i).available_triple q.2 q.1,rfl⟩
  have one (U) (m : U ∈ B.image f) :
      (B.filter fun i => f i = U).card ≤ d^10 * (2*b) := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp m
    apply price_triple c.tags (pay.mono (filter_subset _ _)) (h j hj).2.2.1
    intro i q
    obtain ⟨hi,e⟩ := mem_filter.mp q
    obtain ⟨k,s,_,sub⟩ := h i hi
    exact ⟨k,s,by change f j ⊆ (E i).available; rw [← e]; exact sub⟩
  exact ((pay_image f one).trans (Nat.mul_le_mul_right _ g)).trans_eq (by ring)

include c pay in
theorem kept_bin (p : 0 < b) (l : b ≤ Fintype.card α)
    (h : ∀ i ∈ B, Kept (E i))
    (s : ∀ i ∈ B, b ≤ (E i).support.card ∧ (E i).support.card < 2*b) :
    B.card*b ≤ d^11 * (G * (Fintype.card α)^2) := by
  let ok (i) := (E i).passed (b:=b)
  have trials : Trials B (fun i => (E i).support) 0 ok :=
    ⟨p,by decide,s,fun i m => (h i m).test _⟩
  have cost (f : α → Color b) : (hits B ok f).card ≤
      (2*d^10*G) * b * (kept Finset.univ f).card^2 := by
    refine retained_bound c (pay.mono (hits_sub B ok f)) ?_
    intro i m
    obtain ⟨q,u⟩ := mem_hits.mp m
    exact ⟨h i q,(s i q).2,u⟩
  have z := trials.quadratic (V:=Finset.univ) (by rwa [card_univ]) cost
  rw [card_univ,pow_zero,mul_one] at z
  have g : B.card*b ≤ 644*factor*(d^10*G*(Fintype.card α)^2) := by
    apply Nat.le_of_mul_le_mul_right _ p
    exact (le_of_eq (by ring : _ = B.card*b^2)).trans (z.trans_eq (by ring))
  exact g.trans ((Nat.mul_le_mul_right _ (c.sample (by decide))).trans_eq (by ring))

include c pay in
/-- The factor 1/b in each dyadic bin removes the logarithm from
the entire cost of the continuing components. -/
theorem kept_count (h : ∀ i ∈ B, Kept (E i)) :
    B.card ≤ d^12 * (G * (Fintype.card α)^2) := by
  have range (i) (m : i ∈ B) : 0 < (E i).support.card ∧ (E i).support.card ≤ Fintype.card α :=
    ⟨lt_of_lt_of_le (by decide) ((h i m).rich _ _ (E i).top).three,card_le_univ _⟩
  have g := geometric_bins (size:=fun i => (E i).support.card) range
    (fun b p l _ sub => kept_bin c (pay.mono sub) p l (fun i m => h i (sub m)))
  exact g.trans ((Nat.mul_le_mul_right _ ((by decide : 2 ≤ 100).trans c.base)).trans_eq (by ring))

end Cell

end Voronoi.Arbitrary
