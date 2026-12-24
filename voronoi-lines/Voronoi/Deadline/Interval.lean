import Voronoi.Deadline.Far

/-!
# The traversal bit chosen by the next selection
-/

namespace Voronoi.Deadline

open Finset Timeline Endpoint Joint Menu Tickets Lookup
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h M : ℕ}
variable {u : ι → ℕ} {i j w : ι} {f : Family u α β}
variable {d : α → Bool} {v : α} {a : Bool} {e : β}

variable {last : ι → ι} {color : ι → κ}

variable [Fintype ι] [LinearOrder ι]
variable {P : α → Finset (Date u)} {A : β → Finset ι}

def Works (f : Family u α β) (last : ι → ι) (A : β → Finset ι) (e : β)
    (i : ι) (a : Bool) :=
  ∀ j ∈ A e, u i < u j →
    let v := (f.port e).1
    ∃ k ∈ short f last v, f.coord (fun _ => a) v i ≤ f.coord (fun _ => a) v k ∧
      f.coord (fun _ => a) v k ≤ f.coord (fun _ => a) v j

theorem works (s : Schedule f last) (h : Separate f last A P) (e : β) (i : ι) :
    ∃ a : Bool, Works f last A e i a ∨ i ∉ A e := by
  by_cases m : i ∈ A e
  case neg => exact ⟨false,.inr m⟩
  let S := (A e).filter fun j => u i < u j
  rcases S.eq_empty_or_nonempty with z|n
  · exact ⟨false,.inl fun j y t => (notMem_empty j
      (z ▸ (show j ∈ S from mem_filter.mpr ⟨y,t⟩))).elim⟩
  obtain ⟨j,l,p⟩ := exists_min_image S u n
  obtain ⟨mj,b⟩ := mem_filter.mp l
  obtain ⟨a,q⟩ := short_between s (h.stop e _ m _ mj b)
  dsimp only [vertex] at q
  rw [h.row _ _ m] at q
  obtain ⟨k,km,l₁,l₂⟩ := q
  refine ⟨a,.inl ?_⟩
  intro w mw lt
  refine ⟨k,km,l₁,l₂.trans ?_⟩
  rcases (p w (mem_filter.mpr ⟨mw,lt⟩)).eq_or_lt with g|g
  · rw [h.unique e mj mw g]
    exact le_rfl
  have z := f.increasing (fun _ => a) false
    ((h.row e j mj).trans (h.row e w mw).symm) g
  dsimp only at z
  rw [h.row _ _ mj] at z
  exact z.le

def subset (A : β → Finset ι) (bit : β → ι → Bool) (a : Bool) (e : β) :=
  (A e).filter fun i => bit e i = a

omit [Fintype ι] [LinearOrder ι] in
theorem together [Fintype β] (A : β → Finset ι) (bit : β → ι → Bool) :
    weight (subset A bit false) + weight (subset A bit true) = weight A := by
  rw [weight,weight,weight,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  simpa only [subset,Bool.not_eq_false] using
    card_filter_add_card_filter_not (s:=A e) (fun i => bit e i = false)

end
end Voronoi.Deadline
