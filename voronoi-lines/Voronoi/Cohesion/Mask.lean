import Voronoi.Cohesion.Order

/-!
# Fixing a layer on which to read the incident orders
-/

namespace Voronoi.Cohesion

open Finset Fast Homogeneous
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}

theorem matched (L : Bool → Finset ι) (w : 4*k < W.card) :
    ∃ I ⊆ W, k < I.card ∧ ∃ j ∈ I, ∀ i ∈ I, ∀ a, i ∈ L a ↔ j ∈ L a := by
  let f (i : ι) := (decide (i ∈ L false),decide (i ∈ L true))
  have maps i (_ : i ∈ W) : f i ∈ (univ : Finset (Bool × Bool)) := mem_univ _
  obtain ⟨y,_,u⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps
    (n:=k) (by rwa [show (univ : Finset (Bool × Bool)).card = 4 by decide])
  obtain ⟨j,l⟩ := card_pos.mp (lt_of_le_of_lt (by omega : 0 ≤ k) u)
  refine ⟨_,filter_subset ..,u,j,l,?_⟩
  intro i h a
  have t := (mem_filter.mp h).2.trans (mem_filter.mp l).2.symm
  cases a
  · simpa [f] using congrArg Prod.fst t
  simpa [f] using congrArg Prod.snd t

theorem frozen {A : Bool → α → Finset α} {L : Bool → Finset ι}
    (p : Split V E F (sameAs c D) W A L)
    (u : I ⊆ W) (l : j ∈ I) (t : ∀ i ∈ I, ∀ a, i ∈ L a ↔ j ∈ L a) :
    Agrees A F I D (earlier (D j)) := by
  refine ⟨ordered ..,fun _ _ => alt _,?_⟩
  intro i s e f a m n x v
  have ne := unequal v
  have r := (p.same m n x ne (u s)).symm.trans ((t i s a).trans (p.same m n x ne (u l)))
  rcases alt c ne with b|b
  · exact ((r.mpr (.inl ⟨b,v⟩)).resolve_right fun q => never b q.1).2
  exact (alt (D i) ne).resolve_right fun z =>
    (r.mp (.inr ⟨b,z⟩)).elim (fun y => never b y.1) (fun y => never v y.2)

end
end Voronoi.Cohesion
