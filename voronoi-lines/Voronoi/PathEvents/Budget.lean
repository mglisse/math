import Voronoi.PathEvents.Selected

/-!
# Moving the interval budget from chosen nodes to right ends
-/

namespace Voronoi.PathEvents

open Finset Timeline Rounding
open scoped Classical
noncomputable section

variable {ι κ α : Type} [LinearOrder ι] [LinearOrder κ]
variable {T U : Finset ι} {B : α × α → Finset ι} {D : α × α → Finset κ}
variable {v : ι → κ} {m n h : ℕ}

variable [Fintype α]

theorem budget (h : Budget D m n) (b : Monotone v) (r : α × α → ι → κ)
    (a : ∀ e, Inside (B e) v (r e)) (s : ∀ e, ∀ i ∈ B e, r e i ∈ D e) :
    Budget B (2*m) (2*n) := by
  intro V P l ch
  choose U u t g using fun e => every (V e)
  let A := fun e => (U e).image (r e)
  let Q := fun x => (P x).image v
  have cmp (e) : Inside (V e) v (r e) :=
    ⟨fun i x => (a e).right i (l e x),fun i x j y => (a e).step i (l e x) j (l e y)⟩
  have upper : mass univ V ≤ 2*mass univ A := by
    unfold mass A
    rw [mul_sum]
    refine sum_le_sum ?_
    intro e _
    rw [card_image_of_injOn ((cmp e).mono.injOn.mono (coe_subset.mpr (u e)))]
    exact t e
  have incl (e) : A e ⊆ D e := by
    intro x z
    obtain ⟨i,p,rfl⟩ := mem_image.mp z
    exact s _ _ (l e (u e p))
  have moved : Charged univ A Q := by
    intro e y
    exact ⟨(cmp e).move b (u e) (g e) (ch e y).1,(cmp e).move b (u e) (g e) (ch e y).2⟩
  have pay := h incl moved
  have w : weight Q ≤ weight P := sum_le_sum (fun _ _ => card_image_le)
  exact upper.trans ((Nat.mul_le_mul_left 2 (pay.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left n w) m))).trans_eq (by ring))

end
end Voronoi.PathEvents
