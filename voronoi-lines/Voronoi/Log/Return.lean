import Voronoi.Log.Layer
import Voronoi.Log.Test

/-!
# Simultaneous returns before and after the current layer
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
variable [LinearOrder ι] {U : Finset ι}

theorem past (f : ι → Fin m) (U : Finset ι) :
    (U.filter fun x => ¬ ∃ y ∈ U, y < x ∧ f y = f x).card ≤ m := by
  let S := U.filter fun x => ¬ ∃ y ∈ U, y < x ∧ f y = f x
  have inj : Set.InjOn f (S : Set ι) := by
    intro x hx y hy e
    obtain ⟨a,b⟩ := mem_filter.mp hx
    obtain ⟨c,d⟩ := mem_filter.mp hy
    exact le_antisymm (le_of_not_gt fun h => b ⟨_,c,h,e.symm⟩)
      (le_of_not_gt fun h => d ⟨_,a,h,e⟩)
  rw [← card_image_of_injOn inj]
  exact (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem returns [Fintype α] (f : α → ι → Fin m)
    (many : Fintype.card α * (m+m) < U.card) :
    ∃ t ∈ U, ∀ e, (∃ i ∈ U, i < t ∧ f e i = f e t) ∧ (∃ j ∈ U, t < j ∧ f e j = f e t) := by
  let lost (e : α) := (U.filter fun t => ¬ ∃ i ∈ U, i < t ∧ f e i = f e t) ∪
    (U.filter fun t => ¬ ∃ j ∈ U, t < j ∧ f e j = f e t)
  have size (e : α) (_ : e ∈ univ) : (lost e).card ≤ m+m :=
    (card_union_le _ _).trans
      (Nat.add_le_add (past (f e) U) (past (ι:=ιᵒᵈ) (f e) U))
  have miss : ¬ U ⊆ univ.biUnion lost := by
    intro sub
    have le := (card_le_card sub).trans (Storage.union_card_le univ _ size)
    rw [card_univ] at le
    exact many.not_ge le
  obtain ⟨t,ht,ok⟩ := not_subset.mp miss
  refine ⟨t,ht,fun e => ?_⟩
  have p := fun h => ok (mem_biUnion.mpr ⟨e,mem_univ _,h⟩)
  exact ⟨by_contra fun h => p (mem_union_left _ (mem_filter.mpr ⟨ht,h⟩)),
    by_contra fun h => p (mem_union_right _ (mem_filter.mpr ⟨ht,h⟩))⟩

namespace Gate

open Set Exponent.Nearest LiftedSlice
open scoped unitInterval RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : α → Site E} {V : Finset α} {s : α → Bool} {i j k l : α}
variable {G : Gate E} {P Q X Y : E} {u v t L H : ℝ} {S : Set E}


theorem of_climb {Z : E}
    (l : Climb {z | G.Visit A V s i j z} (G.level (A i) (A j)) Y X)
    (r : Climb {z | G.Visit A V s i j z} (G.level (A i) (A j)) X Z)
    (cur : G.level (A i) (A j) X ∈ Set.Icc L H)
    (first : ‖(A i).foot Y‖^2 < L ∧ ‖(A j).foot Y‖^2 < L)
    (last : H < ‖(A i).foot Z‖^2 ∧ H < ‖(A j).foot Z‖^2) :
    Nonempty (G.Motion A V s i j X L H) := by
  obtain ⟨p,h,a,t,e⟩ := l.through r
  refine ⟨p.extend,p.continuous_extend,?_,?_,⟨t,t.2,?_⟩,cur,?_,?_⟩
  · intro s
    have mem : p.extend s ∈ Set.range p := by
      rw [← p.extend_range]
      exact ⟨s,rfl⟩
    obtain ⟨u,d⟩ := mem
    rw [← d]
    exact h u
  · intro i hi j hj le
    dsimp only
    rw [Path.extend_apply _ hi,Path.extend_apply _ hj]
    exact a (show (⟨i,hi⟩:I) ≤ ⟨j,hj⟩ from le)
  · rwa [Path.extend_apply _ t.2]
  · rwa [Path.extend_zero]
  · rwa [Path.extend_one]

end Gate

open Exponent.Nearest LiftedSlice
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {v w : α → β} {S T : Finset α} {e f : α}
variable {A : β → Site E} {V : Finset β} {s : β → Bool} {G : Gate E}

structure Step (G : Gate E) (A : β → Site E) (V : Finset β) (s : β → Bool)
    (i j : β) (X : E) (L H : ℝ) : Prop where
  visit : G.Visit A V s i j X
  left : ‖(A i).foot X‖^2 ∈ Set.Icc L H
  right : ‖(A j).foot X‖^2 ∈ Set.Icc L H

theorem Step.level {i j : β} {X : E} {L H : ℝ}
    (p : Step G A V s i j X L H) :
    G.level (A i) (A j) X ∈ Set.Icc L H := p.visit.cuts.level_bounds p.left p.right

def loss (m : ℕ) := 4 * (m+m)

variable {L H : ι → ℝ} {X : ι → α → E}

theorem steps (codes : Gate.Codes E m) (sk : Skew A)
    (simple : Function.Injective (fun e => (v e,w e)))
    (ord : ∀ ⦃i j⦄, i < j → H i < L j)
    (pass : ∀ t e, Step G A V s (v e) (w e) (X t e) (L t) (H t))
    (small : S.card ≤ 4) (many : loss m < U.card) :
    ∃ t ∈ U, ∀ e ∈ S, Nonempty ((Layer.mk G A s (X t) (L t) (H t) sk simple).Moves S e) := by
  let W := labels v w S
  have cap : W.card ≤ 8 := labels_le.trans (by omega)
  have sub : W ⊆ V := by
    obtain ⟨t,_⟩ := card_pos.mp ((Nat.zero_le _).trans_lt many)
    refine union_subset ?_ ?_
    · exact image_subset_iff.mpr fun e _ => (pass t e).visit.left
    · exact image_subset_iff.mpr fun e _ => (pass t e).visit.right
  have win (t : ι) (e : S) := (pass t e).visit.shrink sub (labels_v e.2) (labels_w e.2)
  choose c g using fun e : S => codes G A W cap s (v e) (w e)
  obtain ⟨t,mt,good⟩ := returns (fun (e : S) i => c e (X i e)) (U:=U)
    ((Nat.mul_le_mul_right _ ((Fintype.card_coe S).le.trans small)).trans_lt many)
  refine ⟨t,mt,?_⟩
  intro x hx
  let e : S := ⟨x,hx⟩
  obtain ⟨⟨i,_,li,a⟩,⟨j,_,lj,b⟩⟩ := good e
  have l := ord li
  have r := ord lj
  exact Gate.of_climb (g e _ _ (win i e) a
    (((pass i e).level.2.trans_lt l).le.trans (pass t e).level.1))
    (g e _ _ (win t e) b.symm (((pass t e).level.2.trans_lt r).le.trans (pass j e).level.1))
    (pass t e).level ⟨(pass i e).left.2.trans_lt l,(pass i e).right.2.trans_lt l⟩
    ⟨r.trans_le (pass j e).left.1,r.trans_le (pass j e).right.1⟩

theorem step_bound [Fintype α] [Fintype ι] (codes : Gate.Codes E m) (sk : Skew A)
    (simple : Function.Injective (fun e => (v e,w e)))
    (ord : ∀ ⦃i j⦄, i < j → H i < L j)
    (pass : ∀ t e, Step G A V s (v e) (w e) (X t e) (L t) (H t))
    (size : (Fintype.card α)^2 ≤ 2^h) (big : Cut.Overlap.layers (loss m) ≤ Fintype.card ι) :
    Charged univ v w (Cut.Overlap.cost (Fintype.card ι) h) :=
  Layer.charge (fun t => ⟨G,A,s,X t,L t,H t,sk,simple⟩) size big
    (fun _ small _ many => steps codes sk simple ord pass small many)

end Voronoi.Log
