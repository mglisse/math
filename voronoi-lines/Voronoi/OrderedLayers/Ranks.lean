import Voronoi.FixedOrder.Theorem

/-!
# Long chains or large antichains at different thresholds
-/

namespace Voronoi.OrderedLayers

open Finset Fast Homogeneous Cohesion
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}
variable {p t : ℕ} {L : Finset (Finset ι)} {v : α → β}

theorem thin (p : Strict S P) (size : m*n < S.card) :
    (∃ T ⊆ S, m < T.card ∧ IsChain P (T : Set α)) ∨
    (∃ T ⊆ S, n < T.card ∧ IsAntichain P (T : Set α)) := by
  refine or_iff_not_imp_left.mpr fun large => ?_
  choose A a b using longest S P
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
    (n:=n) (by rwa [card_range])
  refine ⟨_,filter_subset ..,r,?_⟩
  intro x hx y hy _ l
  obtain ⟨s,v⟩ := mem_filter.mp hx
  obtain ⟨t,w⟩ := mem_filter.mp hy
  exact (rank_lt p s l t (a x) (b y)).ne (v.trans w.symm)

end
end Voronoi.OrderedLayers
