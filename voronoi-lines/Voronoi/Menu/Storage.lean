import Voronoi.Menu.Mean

/-!
# Simultaneous access to records and directions
-/

namespace Voronoi.Menu

open Finset Timeline Rounding
open scoped Classical
noncomputable section

variable {α β κ ι : Type} {n m k b r C D M L : ℕ}
variable {v : β → α} {x : α} {e : β} {i j t : ι} {z : κ}

variable [Fintype ι] [LinearOrder ι]
variable {ask : Atom κ β ι → Atom κ β ι → Prop}
variable {P : α → Finset ι} {A : β → Finset ι} {R : Finset κ}

variable [Fintype β]
variable {w : α → ι → ℝ}

variable [Fintype α]

/-- A stored ticket of a row stands for an interval extending
between all the slots served by that ticket. -/
structure Access (v : β → α) (ask : Atom κ β ι → Atom κ β ι → Prop) (M L : ℕ) where
  keep : Finset κ
  ready : β → ι → Prop
  tick : β → ι → ℕ
  out : α → ι → Finset β
  stock : Finset (β × ℕ)
  satisfies : Meets ask (· ∈ keep) ready
  stored : keep.card ≤ L*M
  paid : stock.card ≤ L*M
  degree : ∀ x t, (out x t).card ≤ L
  listed : ∀ ⦃e i⦄, ready e i → (e,tick e i) ∈ stock
  between : ∀ ⦃e i j t⦄, ready e j → i ≤ t → t ≤ j → tick e i = tick e j → e ∈ out (v e) t

def rate (D : ℕ) := 4 * budget D

theorem Contract.access [Fintype κ] (h : Contract v ask M D) (pn : 0 < M) :
    Nonempty (Access v ask M (rate D)) := by
  obtain ⟨f⟩ := h.mix pn
  let T (e : β) := (f.slots e).image (Prod.mk e)
  refine ⟨f.keep,f.hot,f.tick,f.out,univ.biUnion T,f.covers,
    f.keep_size.trans ?_,?_,f.out_size,?_,fun _ _ _ _ => f.included⟩
  · rw [rate,mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)
  · refine (card_biUnion_le).trans ((sum_le_sum (fun e _ =>
      show (T e).card ≤ (f.slots e).card from card_image_le)).trans ?_)
    rw [rate,mul_assoc]
    exact f.volume
  · intro e i s
    exact mem_biUnion.mpr ⟨e,mem_univ _,mem_image_of_mem (Prod.mk e) (f.slot s)⟩

end
end Voronoi.Menu
