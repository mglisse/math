import Voronoi.Recursive.Siblings
import Voronoi.ContactOrder.Parts

/-!
# Ordering the windows for a common choice of sides
-/

namespace Voronoi.Recursive

open Finset Timeline Endpoint Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {P : α → Finset ι}
variable {k n C D t s r L d h b m R : ℕ} {x y : α} {i j l : ι}
variable {a : Bool} {e : α × α} {U : Finset (α × α)}
variable {z z' : Tag α ι × Tag α ι} {c : Tag α ι}
variable {H : Finset (Tag α ι × Tag α ι)}

def slot (σ : Fin b → Bool) (i : Fin b) :=
  if σ i then b-(i.val+1) else b+i.val

theorem slots (σ : Fin b → Bool) : Function.Injective (slot σ) := by
  intro i j h
  unfold slot at h
  split_ifs at h <;> omega

theorem sequence_ok {σ : Fin b → Bool} {v : Fin b → U → ι}
    (m : ∀ i e, v i e ∈ A e.val)
    (s : ∀ i j, i < j → ∀ e f, directed (σ j) (v i e) (v j f)) :
    Many U A b := by
  obtain ⟨p,h⟩ := permutation _ (slots σ)
  refine ⟨fun i => v (p.symm i),fun _ _ => m _ _,?_⟩
  intro i j ij e f
  have n : ¬ slot σ (p.symm j) ≤ slot σ (p.symm i) := by
    rw [← h,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact ij.not_ge
  rcases lt_or_gt_of_ne (p.symm.injective.ne ij.ne) with l|l
  · have right : σ (p.symm j) = false := by
      unfold slot at n
      split_ifs at n <;> simp_all only [Bool.not_eq_true] <;> omega
    simpa [directed,right] using s _ _ l e f
  · have left : σ (p.symm i) = true := by
      unfold slot at n
      split_ifs at n <;> first | assumption | omega
    simpa [directed,left] using s _ _ l f e

variable [Fintype α] [Fintype ι]

theorem uniform_sign (sub : ∀ e, (A e).Nonempty → e ∈ U) (lim : Limit U A b C)
    (cop : Copies H L) (y : Fin b → H → ι) (σ : Fin b → Bool)
    (m : ∀ i z, y i z ∈ A (labels z.val))
    (s : ∀ i j, i < j → ∀ e f, directed (σ j) (y i e) (y j f))
    (active : ∀ z ∈ H, (A (labels z)).Nonempty) : Cheap H (L*C) := by
  have present (e : H.image labels) : ∃ z : H, labels z.val = e.val := by
    obtain ⟨z,h,t⟩ := mem_image.mp e.property
    exact ⟨⟨z,h⟩,t⟩
  choose z hz using present
  refine ContactOrder.projected cop (lim _ ?_ (sequence_ok (σ:=σ) (v:=fun i e => y i (z e))
    (fun i e => (hz e) ▸ m i (z e)) (fun _ _ h e f => s _ _ h (z e) (z f))))
  intro e h
  obtain ⟨w,r,rfl⟩ := mem_image.mp h
  exact sub _ (active w r)

theorem signs (sub : ∀ e, (A e).Nonempty → e ∈ U) (lim : Limit U A b C)
    (cop : Copies H L) (y : Fin b → H → ι) (σ : H → Fin b → Bool)
    (m : ∀ i z, y i z ∈ A (labels z.val))
    (s : ∀ i j, i < j → ∀ e f, directed (σ f j) (y i e) (y j f))
    (active : ∀ z ∈ H, (A (labels z)).Nonempty) : Cheap H (L*C*(2*2^b)) := by
  let code z := if h : z ∈ H then σ ⟨z,h⟩ else fun _ => false
  refine ContactOrder.finite_code code (by simp) ?_
  rintro F h ⟨z,hz⟩ eq
  let f : F → H := fun v => ⟨v.val,h v.property⟩
  refine uniform_sign sub lim (ContactOrder.fewer cop h) (fun i w => y i (f w)) (code z)
    (fun i w => m _ _) ?_ (fun _ hw => active _ (h hw))
  intro i j t e w
  have q : code z = σ (f w) := (eq z hz w.val w.property).trans (dif_pos (h w.property))
  rw [q]
  exact s i j t _ _

end
end Voronoi.Recursive
