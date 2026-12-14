import Voronoi.Exponent.MarkTrace

/-!
# The exponent from local tree conditions

It suffices to find a large class, a common tree, local branching
bounds, a bound on the number of costly steps per path and sparse
graph classes at each stop. The storage and clique hypotheses are
then theorems. In particular no exponent is spent on the number
of distinct occupied bands.
-/

namespace Voronoi.Exponent.Count

open Finset

variable {α ν κ : Type*} [LinearOrder α] [DecidableEq ν] {M : Finset (Finset α)}
variable {V : Finset α} {T : Tree α ν} {B R h r q L k n m Z : ℕ} {u C : ℝ}

def Allowance (n m h L R Z B : ℕ) (u C : ℝ) : Prop :=
  (0 < B ∧ (B:ℝ) ≤ C*(n:ℝ)^u) ∧
  let W := C*(1+Real.log (n:ℝ))^m
  (Z:ℝ) ≤ W ∧ (R:ℝ)+2 ≤ W ∧ ((h+1:ℕ):ℝ) ≤ W ∧ (L:ℝ) ≤ W

noncomputable def Plan.account (p : Plan V M T κ k q L B R h r)
    (size : V.card ≤ n) (small : k ≤ 2) (cost : Allowance n m h L R Z B u C) :
    Account α (ℕ × ν) κ (α × α) n q (r+1) h m u C where
  V := V
  total := size
  G := p.G
  available := p.available
  pairs := support M
  family := p.copies
  marks := M
  anc := T.ancestors M h
  depth := Prod.fst
  k := k
  small := small
  Z := Z
  H := h+1
  L := L
  R := R
  B := B
  classes := p.classes
  branches := cost.1
  tree := p.replicate cost.1.1
  ancestors := T.ancestor_bound M h
  cover := fun S hs => ⟨(p.marks S hs).2,_,p.subset hs,p.stored hs⟩
  logs := cost.2

universe a v c

/-- Inequality (3) from one common tree on a sufficiently large
part of the mark set. There is no need to identify the part until
after the bound on n and the individual data are fixed. -/
theorem mark_bound {ε : ℝ} (pos : 0 < ε) :
    ∃ q : ℕ, 0 < q ∧ ∀ r : ℕ, ∃ u : ℝ, 0 < u ∧
    ∀ h m : ℕ, ∀ C : ℝ, 1 ≤ C → ∃ D : ℝ, 0 < D ∧
    ∀ n : ℕ, 1 ≤ n → ∀ {α : Type a} {ν : Type v} {κ : Type c},
    ∀ [LinearOrder α] [DecidableEq ν] (V : Finset α), V.card ≤ n →
    ∀ (M M' : Finset (Finset α)), M ⊆ M' →
    ∀ (T : Tree α ν) (k L B R Z : ℕ), k ≤ 2 → M'.card ≤ Z*M.card →
    Allowance n m h L R Z B u C → Plan V M T κ k q L B R h r →
      (M'.card:ℝ) ≤ (support M').card * (D*(n:ℝ)^ε) := by
  obtain ⟨q,pq,br⟩ := subpolynomial.{a,v,c,a} pos
  refine ⟨q,pq,fun r => ?_⟩
  obtain ⟨u,pu,loss⟩ := br (r+1)
  refine ⟨u,pu,fun h m C pc => ?_⟩
  obtain ⟨D,pd,g⟩ := loss h m C pc
  refine ⟨D,pd,?_⟩
  intro n hn α ν κ _ _ V size M M' sub T k L B R Z small large cost p
  have a : (M'.card:ℝ) ≤ (Z:ℝ)*M.card := by exact_mod_cast large
  have b : ((support M).card:ℝ) ≤ (support M').card := by
    exact_mod_cast card_le_card (support_mono sub)
  exact (a.trans (g n hn (p.account size small cost))).trans
    (mul_le_mul_of_nonneg_right b (by positivity))

end Voronoi.Exponent.Count
