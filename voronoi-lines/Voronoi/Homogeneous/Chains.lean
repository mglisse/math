import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Order.Antichain
import Mathlib.Order.Preorder.Chain
import Mathlib.Data.Finset.Max

/-!
# Large chains or antichains on a finite set
-/

namespace Voronoi.Homogeneous

open Finset
open scoped Classical
noncomputable section

variable {α β ι : Type} {S T E F : Finset α} {R P : α → α → Prop}
variable {W J : Finset ι} {C : ι → α → α → Prop}
variable {m n h d b k i : ℕ} {a : Bool} {v : α → β} {V : Bool → α → β}
variable {e f g x y z : α}

structure Strict (S : Finset α) (R : α → α → Prop) : Prop where
  diff : ∀ ⦃x⦄, x ∈ S → ¬R x x
  step : ∀ ⦃x y z⦄, x ∈ S → y ∈ S → z ∈ S → R x y → R y z → R x z

theorem Strict.sub (p : Strict S R) (s : T ⊆ S) : Strict T R :=
  ⟨fun _ a => p.diff (s a), fun _ _ _ a b c => p.step (s a) (s b) (s c)⟩

def below (S : Finset α) (R : α → α → Prop) (x : α) : Finset (Finset α) :=
  S.powerset.filter fun T => IsChain R (T : Set α) ∧ ∀ y ∈ T, R y x

theorem longest (S : Finset α) (R : α → α → Prop) (x : α) :
    ∃ T ∈ below S R x, ∀ U ∈ below S R x, U.card ≤ T.card := by
  refine exists_max_image _ card ⟨∅,?_⟩
  simp [below]

theorem rank_lt (p : Strict S R) (a : x ∈ S) (l : R x y)
    (b : y ∈ S) {A B : Finset α} (z : A ∈ below S R x)
    (t : ∀ U ∈ below S R y, U.card ≤ B.card) : A.card < B.card := by
  obtain ⟨sub,chain,u⟩ := mem_filter.mp z
  have v := mem_powerset.mp sub
  have ne : x ∉ A := fun m => p.diff a (u x m)
  have w : insert x A ∈ below S R y := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset a v),?_,?_⟩
    · rw [coe_insert]
      exact chain.insert fun z m _ => .inr (u z m)
    intro z m
    rcases mem_insert.mp m with rfl|m
    · exact l
    exact p.step (v m) a b (u z m) l
  exact lt_of_lt_of_le (by rw [card_insert_of_notMem ne]; omega) (t _ w)

theorem dichotomy (p : Strict S R) (size : m^2 < S.card) :
    ∃ T ⊆ S, m < T.card ∧ (IsChain R (T : Set α) ∨ IsAntichain R (T : Set α)) := by
  by_cases large : ∃ T ⊆ S, m < T.card ∧ IsChain R (T : Set α)
  · obtain ⟨T,a,b,c⟩ := large
    exact ⟨T,a,b,.inl c⟩
  choose A a b using longest S R
  let f x := (A x).card
  have rank x (s : x ∈ S) : f x ∈ range m := by
    obtain ⟨sub,chain,u⟩ := mem_filter.mp (a x)
    have ne : x ∉ A x := fun v => p.diff s (u _ v)
    apply mem_range.mpr
    by_contra! h
    refine large ⟨insert x (A x),insert_subset s (mem_powerset.mp sub),?_,?_⟩
    · rw [card_insert_of_notMem ne]
      exact Nat.lt_succ_of_le h
    rw [coe_insert]
    exact chain.insert fun z v _ => .inr (u z v)
  obtain ⟨j,_,r⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to rank
    (n:=m) (by rwa [card_range,← sq])
  refine ⟨_,filter_subset ..,r,.inr ?_⟩
  intro x hx y hy _ l
  obtain ⟨s,v⟩ := mem_filter.mp hx
  obtain ⟨t,w⟩ := mem_filter.mp hy
  exact (rank_lt p s l t (a x) (b y)).ne (v.trans w.symm)

end
end Voronoi.Homogeneous
