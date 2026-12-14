import Voronoi.Exponent.Monomials
import Mathlib.Topology.Order.Compact

/-!
# Common parameters for a fixed test graph

The input about semialgebraic sets is stated as a finite set of cuts.
This file treats the two common uses of such a decomposition in
EXPONENT.md: simultaneous truth, and a common interval with continuous
selections of bounded variation.
-/

namespace Voronoi.Exponent

open Set

variable {ι J : Type*} {D : ℕ}

/-- More disjoint ranges than cuts leave one entirely untouched. -/
theorem avoids {C : Finset ℝ} {S : Finset ι} {I : ι → Set ℝ}
    (many : C.card < S.card) (disj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (I i) (I j)) :
    ∃ i ∈ S, ∀ x ∈ I i, x ∉ C := by
  by_contra! h
  choose! p hp hc using h
  have inj : Set.InjOn p S := by
    intro i hi j hj eq
    by_contra ne
    exact Set.disjoint_left.mp (disj i hi j hj ne) (hp i hi) (eq.symm ▸ hp j hj)
  exact many.not_ge (Finset.card_le_card_of_injOn p hc inj)

/-- Abstract consequence of a common one-variable decomposition.
The test for each edge can initially pass at different points. -/
theorem common_parameter {C : Finset ℝ} {S : Finset ι} {I : ι → Set ℝ}
    {P : J → ℝ → Prop} (many : C.card < S.card)
    (disj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (I i) (I j))
    (nonempty : ∀ i ∈ S, (I i).Nonempty)
    (hit : ∀ i ∈ S, ∀ j, ∃ t ∈ I i, P j t)
    (cuts : ∀ i ∈ S, (∀ x ∈ I i, x ∉ C) →
      ∀ j t u, t ∈ I i → u ∈ I i → P j t → P j u) :
    ∃ i ∈ S, ∃ t ∈ I i, ∀ j, P j t := by
  obtain ⟨i,hi,free⟩ := avoids many disj
  obtain ⟨t,ht⟩ := nonempty _ hi
  refine ⟨i,hi,t,ht,fun j => ?_⟩
  obtain ⟨s,hs,pass⟩ := hit i hi j
  exact cuts i hi free j s t hs ht pass

namespace Monomials

/-- On one interval a selected positive graph is subject to the same
two monomials throughout. -/
structure Piece (Y : ℝ → ℝ) (K : ℝ) (D : ℕ) (u v : ℝ) : Prop where
  cont : ContinuousOn Y (Icc u v)
  balance : ∃ m n : Term, (m.i ≠ n.i ∨ m.j ≠ n.j) ∧ m.i ≤ D ∧ n.i ≤ D ∧
    ∀ t ∈ Icc u v, 0 < Y t ∧ Within K (m.value t (Y t)) (n.value t (Y t))

noncomputable def factor (K : ℝ) (D : ℕ) := K*K*((4:ℝ)^D*4^D)

/-- A cut-free span crossing a sufficiently large gap supplies (14)
simultaneously for all the selected functions. -/
theorem common_interval {C : Finset ℝ} {S : Finset ι} {u v : ι → ℝ}
    {Y : J → ℝ → ℝ} {K : ℝ} (one : 1 ≤ K) (many : C.card < S.card)
    (disj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (Icc (u i) (v i)) (Icc (u j) (v j)))
    (pos : ∀ i ∈ S, 0 < u i) (wide : ∀ i ∈ S, K*K*u i < v i)
    (margin : ∀ i ∈ S, 16*u i ≤ v i)
    (cuts : ∀ i ∈ S, (∀ x ∈ Icc (u i) (v i), x ∉ C) →
      ∀ j, Piece (Y j) K D (u i) (v i)) :
    ∃ i ∈ S, ∃ θ : ℝ, 0 < θ ∧ (∀ x ∈ Icc (u i) (v i), x ∉ C) ∧
      Icc (θ/4) (4*θ) ⊆ Icc (u i) (v i) ∧ ∀ j,
      ContinuousOn (Y j) (Icc (θ/4) (4*θ)) ∧
      ∀ t ∈ Icc (θ/4) (4*θ), Within (factor K D) (Y j t) (Y j θ) := by
  obtain ⟨i,hi,free⟩ := avoids (I:=fun i => Icc (u i) (v i)) many disj
  let θ := 4*u i
  have p := pos i hi
  have pt : 0 < θ := by unfold θ; positivity
  have sub : Icc (θ/4) (4*θ) ⊆ Icc (u i) (v i) := by
    unfold θ
    exact Icc_subset_Icc (by linarith) (by linarith only [margin i hi])
  refine ⟨i,hi,θ,pt,free,sub,fun j => ⟨(cuts _ hi free j).cont.mono sub,?_⟩⟩
  intro t ht
  obtain ⟨m,n,d,mi,ni,sel⟩ := (cuts _ hi free j).balance
  have hθ : θ ∈ Icc (θ/4) (4*θ) := ⟨by linarith, by linarith⟩
  have tw : Within 4 t θ := ⟨by linarith only [ht.1,pt],pt,ht.2,by linarith only [ht.1]⟩
  exact wide_interval p (wide i hi) one sel d mi ni (sub ht) (sub hθ) tw (by norm_num)

end Monomials

end Voronoi.Exponent
