import Voronoi.Recursive.Transfer

/-!
# A test on b+1 blocks of depths from a test on b time windows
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

variable [Fintype α] [Fintype ι] [Nonempty ι]

omit [Fintype α] in
theorem fixed_home (same : ∀ z ∈ H, origin d z.1 = origin d z.2)
    (a : Bool) (x : Tag α ι) :
    (ContactOrder.values H (fun z => origin d z.1) a x).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  simp only [ContactOrder.values,mem_image,mem_filter] at hi hj
  obtain ⟨z,⟨m,e⟩,rfl⟩ := hi
  obtain ⟨w,⟨u,v⟩,rfl⟩ := hj
  have eq := e.trans v.symm
  cases a
  · exact congrArg (origin d) eq
  · exact ((same z m).trans (congrArg (origin d) eq)).trans (same w u).symm

def priceTest (L b : ℕ) := L * (2*2^b) * (2*1)

theorem test (sub : ∀ e, (A e).Nonempty → e ∈ U) (lim : Limit U A b C) (L : ℕ) :
    tree.Test A L (b+1) (priceTest L b * C) := by
  rintro H cop ⟨w,m,l⟩
  rcases H.eq_empty_or_nonempty with h|h
  · intro p; simp [h]
  letI : Nonempty H := h.to_subtype
  obtain ⟨z,_,bound⟩ := exists_max_image univ (w 0) univ_nonempty
  let d := w 0 z
  have bot (e : H) : w 0 e ≤ d := bound e (mem_univ _)
  have home : ∀ e ∈ H, origin d e.1 = origin d e.2 :=
    fun e h => coincide (m 0 ⟨e,h⟩) (bot _)
  rw [show priceTest L b * C = L*C*(2*2^b)*(2*1) by unfold priceTest; ring]
  refine ContactOrder.by_code _ (fixed_home home) ?_
  intro F h _ eq
  let f : F → H := fun v => ⟨v.val,h v.property⟩
  obtain ⟨y,σ,mem,sep⟩ := swings (H:=F) (A:=A) (d:=d) (w:=fun i v => w i (f v))
    (fun i v => m i (f v)) (fun _ _ lt e v => l _ _ lt (f e) (f v))
    (fun v => bot _) (fun i v => l 0 i.succ (Fin.succ_pos _) z (f v))
    (fun e v => eq _ e.property _ v.property)
  refine signs sub lim (ContactOrder.fewer cop h) y σ mem sep ?_
  intro v hv
  obtain ⟨_,i,a,_⟩ := m 0 (f ⟨v,hv⟩)
  exact ⟨i,a⟩

end
end Voronoi.Recursive
