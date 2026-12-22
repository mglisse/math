import Voronoi.ContactOrder.Parts
import Voronoi.Exponent.Codes

/-!
# Pricing edges when a label can have many copies
-/

namespace Voronoi.Copies

open Finset Exponent Exponent.Count Nearest Budget Orders Timeline
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} [Fintype α] [LinearOrder α] [Fintype β]
variable {F G : α → α → Prop} {M N : Finset (Finset α)} {p : β → α} {v : α → α → β}
variable {a b k n q m D L : ℕ}

/-- A fixed pair sees just one copy at each endpoint. The weights live on
copies. The graph and all subsequent geometric tests use the original labels. -/
def Price (p : β → α) (v : α → α → β) (F : α → α → Prop) (D : ℕ) :=
  ∀ E : Finset (β × β), (∀ e ∈ E, F (p e.1) (p e.2) ∧ v (p e.1) (p e.2) = e.1 ∧
    v (p e.2) (p e.1) = e.2) → Cheap E D

namespace Price

omit [Fintype α] [LinearOrder α] in
theorem mono (h : Price p v G D) (s : ∀ ⦃x y⦄, F x y → G x y) : Price p v F D :=
  fun _ r => h _ fun e m => ⟨s (r e m).1,(r e m).2⟩

omit [Fintype α] [LinearOrder α] in
theorem grow (h : Price p v F D) (s : D ≤ L) : Price p v F L :=
  fun _ r w => (h _ r w).trans (Nat.mul_le_mul_right _ s)

omit [Fintype α] [LinearOrder α] in
theorem empty (h : ∀ x y, ¬ F x y) : Price p v F D := by
  intro E g w
  have t : E = ∅ := eq_empty_iff_forall_notMem.mpr fun e m => h _ _ (g e m).1
  simp [t]

omit [Fintype α] [LinearOrder α] in
theorem symm (h : Price p v F D) : Price p v (fun x y => F y x) D := by
  intro E g w
  have b := h (E.image Prod.swap) (by
    rintro e he
    obtain ⟨z,m,rfl⟩ := mem_image.mp he
    exact ⟨(g _ m).1,(g _ m).2.2,(g _ m).2.1⟩) w
  rw [sum_image (Prod.swap_injective.injOn)] at b
  exact le_trans (sum_le_sum fun _ _ => (min_comm _ _).le) b

theorem sparse (s : Sparse univ F q L) (size : (univ : Finset α).card ≤ 2^q) :
    Price p v F (density L) := by
  intro E g w
  let f := Prod.map p p
  let c := fun x => ∑ z : β with p z = x, w z
  have h : ∑ x, c x = ∑ z, w z := sum_fiberwise _ _ _
  have bound (z : β) : w z ≤ c (p z) :=
    single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  have b := Orders.cheap (E:=E.image f) s size (by
    intro e he
    obtain ⟨z,m,rfl⟩ := mem_image.mp he
    exact (g z m).1) c
  have inj : Set.InjOn f (E : Set (β × β)) := by
    intro x hx y hy d
    have e : p x.1 = p y.1 := congrArg Prod.fst d
    have l : p x.2 = p y.2 := congrArg Prod.snd d
    exact Prod.ext ((g x hx).2.1.symm.trans (by rw [e,l]; exact (g y hy).2.1))
      ((g x hx).2.2.symm.trans (by rw [e,l]; exact (g y hy).2.2))
  rw [sum_image inj,h] at b
  exact (sum_le_sum fun _ _ => min_le_min (bound _) (bound _)).trans b

end Price

end
end Voronoi.Copies
