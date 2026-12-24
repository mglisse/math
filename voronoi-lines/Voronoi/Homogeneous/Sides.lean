import Voronoi.Homogeneous.Two
import Mathlib.Data.Finset.Prod

/-!
# Keeping the same pattern at all vertices on a side
-/

namespace Voronoi.Homogeneous

open Finset
open scoped Classical
noncomputable section

variable {α β ι : Type} {S T E F : Finset α} {R P : α → α → Prop}
variable {W J : Finset ι} {C : ι → α → α → Prop}
variable {m n h d b k i : ℕ} {a : Bool} {v : α → β} {V : Bool → α → β}
variable {e f g x y z : α}
variable {A : Bool → ι → α → α → Prop} {U : Bool → α → Finset α}
variable {L : Bool → Finset ι}

def mask (C : ι → α → α → Prop) (W : Finset ι) (T : Finset α) :=
  if q : ∃ J, Pattern C W J T then q.choose else ∅

theorem mask_spec (q : ∃ J, Pattern C W J T) : Pattern C W (mask C W T) T := by
  rw [mask,dif_pos q]
  exact q.choose_spec

structure Split (V : Bool → α → β) (E F : Finset α)
    (A : Bool → ι → α → α → Prop) (W : Finset ι)
    (U : Bool → α → Finset α) (L : Bool → Finset ι) : Prop where
  sub : F ⊆ E
  use : ∀ a, L a ⊆ W
  mem : ∀ ⦃e⦄, e ∈ F → ∀ a, e ∈ U a e
  star : ∀ ⦃e⦄, e ∈ F → ∀ a, Star (V a) E (U a e)
  pattern : ∀ ⦃e⦄, e ∈ F → ∀ a, Pattern (A a) W (L a) (U a e)

theorem Split.agree (p : Split V E F A W U L) (m : e ∈ F) (n : f ∈ F)
    (r : U a e = U a f) : V a e = V a f :=
  (p.star m a).center (p.mem m a) (by rw [r]; exact p.mem n a)

theorem select (t : ∀ a, Named (V a) E F (A a) W (U a)) (s : F ⊆ E)
    (hw : W.card ≤ b) (sz : words b * n < F.card) :
    ∃ G ⊆ F, n < G.card ∧ ∃ L, Split V E G A W U L := by
  let f (e : α) := (mask (A false) W (U false e),mask (A true) W (U true e))
  let B := W.powerset ×ˢ W.powerset
  have maps e (m : e ∈ F) : f e ∈ B := mem_product.mpr
    ⟨mem_powerset.mpr (mask_spec (t false m).2.2).sub,
      mem_powerset.mpr (mask_spec (t true m).2.2).sub⟩
  have c : B.card ≤ words b := by
    unfold B words
    rw [card_product,card_powerset]
    have w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
    exact Nat.mul_le_mul w w
  obtain ⟨⟨j,k⟩,l,d⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps
    ((Nat.mul_le_mul_right n c).trans_lt sz)
  obtain ⟨u,v⟩ := mem_product.mp l
  let L : Bool → Finset ι := fun a => if a then k else j
  refine ⟨_,filter_subset ..,d,L,(filter_subset ..).trans s,?_,?_,?_,?_⟩
  · intro a
    cases a
    · exact mem_powerset.mp u
    exact mem_powerset.mp v
  · exact fun _ h a => (t a (mem_filter.mp h).1).1
  · exact fun _ h a => (t a (mem_filter.mp h).1).2.1
  intro e h a
  obtain ⟨m,y⟩ := mem_filter.mp h
  have q : mask (A a) W (U a e) = L a := by
    cases a
    · exact congrArg Prod.fst y
    exact congrArg Prod.snd y
  rw [← q]
  exact mask_spec (t a m).2.2

end
end Voronoi.Homogeneous
