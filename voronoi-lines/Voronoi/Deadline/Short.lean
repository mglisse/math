import Voronoi.Deadline.Data

/-!
# One event at the short vertex for each key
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

/-- Use the last slot of the leaf carrying the key event. -/
def short (f : Family u α β) (last : ι → ι) (v : α) :=
  ((univ.image last).filter fun i => vertex f false i = v).image (late f v)

theorem short_weight [Fintype α] (f : Family u α β) (last : ι → ι) :
    weight (short f last) ≤ (univ.image last).card := by
  refine le_trans (sum_le_sum fun v _ => show (short f last v).card ≤
    ((univ.image last).filter fun i => vertex f false i = v).card from card_image_le) ?_
  exact (card_eq_sum_card_fiberwise (s:=univ.image last) (t:=univ)
    (f:=vertex f false) (fun _ _ => mem_univ _)).symm.le

theorem short_before (q : f.Linked v i w) (a : Bool) :
    f.coord (fun _ => a) v i ≤ f.coord (fun _ => a) v (late f v w) := by
  have g := late_in f v w
  rcases q.1.eq_or_lt with l|l
  · have m : i ∈ leaf f v w := mem_filter.mpr ⟨mem_univ _,l,q⟩
    exact inside m g (le_max' _ _ m) _
  obtain ⟨_,m,x⟩ := mem_filter.mp g
  exact (before (longer q (turn x m.symm)) (l.trans_eq m.symm) _).le

theorem short_between (s : Schedule f last) (q : u (last i) < u j) :
    ∃ a : Bool, let v := vertex f false i
      ∃ k ∈ short f last v, f.coord (fun _ => a) v i ≤ f.coord (fun _ => a) v k ∧
        f.coord (fun _ => a) v k ≤ f.coord (fun _ => a) v j := by
  let v := vertex f false i
  have l := (mem_filter.mp (late_in f v (last i))).2.1
  obtain ⟨a,h⟩ := (f.tree v).either (l.trans_lt q)
  have m : last i ∈ (univ.image last).filter fun i => vertex f false i = v :=
    mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i),s.endpt i⟩
  exact ⟨a,_,mem_image_of_mem (late f v) m,short_before (s.linked i) a,h.le⟩

end
end Voronoi.Deadline
