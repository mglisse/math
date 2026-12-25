import Voronoi.OrderedLayers.Letters

/-!
# A simultaneous monotone subset with an exponent given by the number of words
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

def Covers (c : α → ℕ) (D : ι → α → ℕ) (W : Finset ι) (S : Finset α)
    (L : Finset (Finset ι)) := ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → earlier c x y → word D W x y ∈ L

theorem extract (q : Covers c D W S L) (size : m^L.card < S.card) :
    ∃ T ⊆ S, m < T.card ∧ ∃ J ∈ L, IsChain (before c D W J) (T : Set α) := by
  induction L using Finset.induction_on generalizing S with
  | empty =>
    rw [card_empty,pow_zero] at size
    obtain ⟨x,b,y,d,ne⟩ := one_lt_card.mp size
    rcases alt c ne with l|l
    · exact (notMem_empty _ (q b d l)).elim
    exact (notMem_empty _ (q d b l)).elim
  | @insert J L hj ih =>
    rw [card_insert_of_notMem hj,pow_succ'] at size
    rcases thin (order c D W J S) size with ⟨T,u,z,t⟩|⟨T,u,z,t⟩
    · exact ⟨T,u,z,J,mem_insert_self ..,t⟩
    have r : Covers c D W T L := by
      intro x s y w l
      exact (mem_insert.mp (q (u s) (u w) l)).resolve_left fun b =>
        t s w (unequal l) ⟨l,b⟩
    obtain ⟨U,h,k,I,v,d⟩ := ih r z
    exact ⟨U,h.trans u,k,I,mem_insert_of_mem v,d⟩

theorem monotone (q : Covers c D W S L) (ml : 0 < m)
    (p : L.card ≤ t) (size : m^t < S.card) :
    ∃ T ⊆ S, T.card = m ∧ ∃ J, Pattern (sameAs c D a) W J T := by
  let K := L.filter (· ⊆ W)
  have w : Covers c D W S K := fun _ s _ u v => mem_filter.mpr ⟨q s u v,filter_subset ..⟩
  have b : m^K.card ≤ m^t := Nat.pow_le_pow_right ml ((card_filter_le _ _).trans p)
  obtain ⟨U,s,z,J,l,d⟩ := extract w (b.trans_lt size)
  obtain ⟨T,r,h⟩ := exists_subset_card_eq z.le
  exact ⟨T,r.trans s,h,J,whole (mem_filter.mp l).2 (IsChain.mono (coe_subset.mpr r) d)⟩

end
end Voronoi.OrderedLayers
