import Voronoi.Exponent.ProgramCount

/-!
# The count when there is at most one free child
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
open Storage

variable {B L : ℕ}

/-- A tree with a unique free child and a bounded number of paid visits
per path has polynomially many copies, even allowing ends at every level. -/
theorem copies [DecidableEq β] {S : Finset β} (tree : Replicates B 1 h r S) :
    S.card ≤ (2*B*h+1)^r := by
  induction tree with
  | @stop h r S small => exact small.trans (Nat.one_le_of_lt (by positivity))
  | @split h r S ends ordinary interior cover boundEnd boundOrd boundInt _ _ ih₁ ih₂ =>
    let u := 2*B*h+1
    have free : (ordinary.biUnion id).card ≤ u^(r+1) :=
      (union_card_le ordinary id ih₁).trans
        ((Nat.mul_le_mul_right _ boundOrd).trans_eq (one_mul _))
    have paid : (interior.biUnion id).card ≤ B*u^r :=
      (union_card_le interior id ih₂).trans (Nat.mul_le_mul_right _ boundInt)
    have leaf : ends.card ≤ B*u^r :=
      boundEnd.trans (Nat.le_mul_of_pos_right _ (by unfold u; positivity))
    calc
      _ ≤ (ends ∪ ordinary.biUnion id ∪ interior.biUnion id).card := card_le_card cover
      _ ≤ ends.card + (ordinary.biUnion id).card + (interior.biUnion id).card :=
        (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
      _ ≤ B*u^r + u^(r+1) + B*u^r := Nat.add_le_add (Nat.add_le_add leaf free) paid
      _ = (u+2*B)*u^r := by ring
      _ ≤ (u+2*B)*(u+2*B)^r :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right _ _) r)
      _ = _ := by rw [← pow_succ']; congr 1; unfold u; ring

variable [LinearOrder α] {ν : Type} [DecidableEq ν] {V : Finset α}
variable {M : Finset (Finset α)} {T : Tree α ν}

/-- For X=2 the orientation incurs only an absolute factor per label
and graph code. The exponent in the last factor is at most two. -/
theorem count (p : Program V (occurrences M) T κ q h L B 1 b)
    (fin : p.Finished) (marks : ∀ S ∈ M, S ⊆ V ∧ S.card = k+2)
    (size : V.card ≤ 2^q) (pb : 0 < B) :
    M.card ≤ (support M).card * (2*B*h+1)^(b+1) *
      ((k+2) * ((h+1) * (L * (4*(8*2)^3))))^k := by
  let g := p.toPlan fin marks
  obtain ⟨o,bound,cover⟩ := g.classes.orient (by decide : 1 ≤ 2) size
  let all := ((support M).biUnion g.copies).image (route o)
  have hc : all.card ≤ (support M).card * (2*B*h+1)^(b+1) :=
    card_image_le.trans (union_card_le _ _ fun i hi => copies (g.replicate pb i hi))
  refine le_trans (clique_charge (T.ancestors M h) Prod.fst o k (h+1) _ all M
    (T.ancestor_bound M h) bound ?_) (Nat.mul_le_mul_right _ hc)
  intro S hs
  exact ⟨(marks _ hs).2,_,image_mono (route o) (g.subset hs),routed (g.stored hs) cover⟩

end Voronoi.Log
