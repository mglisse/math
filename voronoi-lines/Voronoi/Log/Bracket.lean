import Voronoi.Log.Tournament

/-!
# Bracketing many objects by the same four references
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}

variable {S : Finset α} {U W : Finset ι}
variable {P : ι → α → α → Prop} {x y z : α}

def OrderedPair (P : ι → α → α → Prop) (i : ι) (x : α) (a : (α × α) × (α × α)) :=
  P i a.1.1 a.1.2 ∧ P i a.1.2 x ∧ P i x a.2.1 ∧ P i a.2.1 a.2.2

abbrev Four (α : Type) := (α × α) × (α × α)

def Four.inside (a : Four α) (S : Finset α) :=
  a.1.1 ∈ S ∧ a.1.2 ∈ S ∧ a.2.1 ∈ S ∧ a.2.2 ∈ S

noncomputable def Four.list (a : Four α) : Finset α := {a.1.1,a.1.2,a.2.1,a.2.2}

theorem Four.mem (a : Four α) : a.inside a.list := by simp [inside,list]

theorem Four.sub (a : Four α) (h : a.inside S) : a.list ⊆ S := by
  intro u hu
  simp only [list,mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

theorem Four.card (a : Four α) : a.list.card ≤ 4 := by
  let f : Fin 4 → α := ![a.1.1,a.1.2,a.2.1,a.2.2]
  have sub : a.list ⊆ univ.image f := by
    intro u hu
    simp only [list,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl
    · exact mem_image.mpr ⟨0,mem_univ _,rfl⟩
    · exact mem_image.mpr ⟨1,mem_univ _,rfl⟩
    · exact mem_image.mpr ⟨2,mem_univ _,rfl⟩
    · exact mem_image.mpr ⟨3,mem_univ _,rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans (by simp))

namespace Tournament

theorem outer (a : Tournament P) (size : 16*shrink b ≤ S.card)
    (hc : W.card ≤ b) :
    ∃ r : Four α, r.inside S ∧ ∃ U ⊆ W, W.card ≤ 36*U.card ∧
      ∃ T ⊆ S, S.card ≤ shrink b ^ 2 * T.card ∧
        ∀ x ∈ T, ∀ i ∈ U, OrderedPair P i x r := by
  have ps := shrink_pos b
  obtain ⟨y,hy,L,ls,lc,A,sa,B,sb,ca,cb,bef,aft⟩ :=
    a.split (S:=S) ((Nat.le_mul_of_pos_right _ ps).trans size) hc
  have big : 16 ≤ B.card :=
    le_of_lt (Nat.lt_of_mul_lt_mul_left (by rw [mul_comm] at size; exact size.trans_lt cb))
  obtain ⟨z,hz,U,us,uc,T,st,C,sc,ct,cc,lo,hi⟩ :=
    a.split big ((card_le_card ls).trans hc)
  obtain ⟨u,hu⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt ca))
  obtain ⟨v,hv⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt cc))
  refine ⟨((u,y),(z,v)),⟨sa hu,hy,sb hz,sb (sc hv)⟩,U,us.trans ls,by omega,T,
    st.trans sb,?_,fun x hx i h => ⟨bef _ hu _ (us h),aft _ (st hx) _ (us h),
      lo _ hx _ h,hi _ hv _ h⟩⟩
  rw [sq,mul_assoc]
  exact cb.le.trans (Nat.mul_le_mul_left _ ct.le)

end Tournament

end Voronoi.Log
