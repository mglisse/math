import Voronoi.FixedOrder.Orders

/-!
# Bounding the maximum degree with a constant loss of density
-/

namespace Voronoi.FixedOrder

open Finset Fast Homogeneous Cohesion Pivots Screen
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}
variable {lo hi : Bool → α → α}
variable {H K R B : α → Finset ι} {l u : Bool → α → α} {t v w : ℕ}

variable {X : Finset α → Prop} {N : ℕ}

theorem pick {v : α → β} (p : 1 < m) : Pick v E m m (fun _ => True) := by
  intro F _ h
  obtain ⟨z,_,sz⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun x s => mem_image_of_mem v s) (n:=m) (s:=F) (t:=F.image v) (by rwa [mul_comm])
  obtain ⟨T,sub,w⟩ := exists_subset_card_eq sz.le
  refine ⟨T,⟨sub.trans (filter_subset ..),by omega,?_⟩,w,trivial⟩
  intro x y a l
  exact (mem_filter.mp (sub a)).2.trans (mem_filter.mp (sub l)).2.symm

theorem keep (V : Bool → α → β) (p : ∀ a, Pick (V a) E N (4*d) X)
    (big : 2*N * vertices V E < E.card) :
    ∃ F ⊆ E, ∃ U : Bool → α → Finset α, (∀ a, Assigned (V a) E F (4*d) X (U a)) ∧
      d * vertices U F < F.card := by
  obtain ⟨F,u,U,q,y,a⟩ := both V p
  refine ⟨_,u,U,q,?_⟩
  rw [Nat.mul_assoc] at big a
  omega

theorem split (p : Basis V E W D P k h M) (u : 0 < d) (b : 4*d ≤ 2^t)
    (big : 2*(4*d) * vertices V E < E.card) :
    ∃ F, ∃ U : Bool → α → Finset α, Basis U F W D P k h M ∧
      Width U F t ∧ d * vertices U F < F.card := by
  obtain ⟨F,z,U,q,v⟩ := keep V (X:=fun _ => True) (fun _ => pick (by omega)) big
  have r := refines z q
  exact ⟨_,U,⟨p.agree.keep r Subset.rfl,r.keep Subset.rfl p.safe⟩,width b q,v⟩

end
end Voronoi.FixedOrder
