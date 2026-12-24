import Voronoi.Deadline.Total

/-!
# The last occurrence is outside a later subtree
-/

namespace Voronoi.LastLeaf

open Finset Timeline Endpoint Joint Menu Tickets Lookup Deadline
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h M : ℕ}
variable {u : ι → ℕ} {i j w : ι} {f : Family u α β}
variable {d : α → Bool} {v : α} {a : Bool} {e : β}

variable {last : ι → ι} {color : ι → κ}

variable {y : ι → ℕ} {far : α → Bool}
variable [Fintype ι] [LinearOrder ι]
variable {P : α → Finset (Date y)} {A : β → Finset ι}

/-- One key event per short label. It cannot be below another
occurrence of the long row strictly later in the accuracy order. -/
structure Escape (f : Family u α β) (last : ι → ι) : Prop where
  endpt : ∀ i, vertex f false (last i) = vertex f false i
  linked : ∀ i, f.Linked (vertex f false i) i (last i)
  outside : ∀ i j, f.row i = f.row j → u i < u j →
    ¬f.Linked (vertex f false i) j (last i)

open Joint.Tree

theorem reverse_room (g : Tree u) (h : ¬(u j ≤ u i ∧ g.room (u j) j = g.room (u j) i)) :
    ∃ b, g.pos b i < g.pos b j := by
  rcases lt_or_ge (u i) (u j) with l|l
  · exact g.either l
  obtain ⟨k,m,n,z⟩ := g.different (fun e => h ⟨l,e.symm⟩)
  have p : ∃ b, label b (g.room k i) < label b (g.room k j) := by
    rcases z.lt_or_gt with q|q
    · exact ⟨false,(label_lt false q).mpr rfl⟩
    · refine ⟨true,lt_of_le_of_ne (le_of_not_gt ?_) (fun e => z (label_inj _ e))⟩
      rw [label_lt true q]
      decide
  obtain ⟨b,w⟩ := p
  have r := g.branch b (m.trans l) m n w
  exact ⟨b,sub_pos.mp (lt_of_lt_of_le (mul_pos (by norm_num) (step_pos ι k)) r)⟩

theorem between (s : Escape f last) (h : f.row i = f.row j) (q : u i < u j) :
    ∃ a : Bool, let v := vertex f false i
      ∃ k ∈ short f last v, f.coord (fun _ => a) v i ≤ f.coord (fun _ => a) v k ∧
        f.coord (fun _ => a) v k ≤ f.coord (fun _ => a) v j := by
  let v := vertex f false i
  obtain ⟨_,l,link⟩ := mem_filter.mp (late_in f v (last i))
  have miss : ¬f.Linked v j (late f v (last i)) :=
    fun r => s.outside i j h q (longer r link)
  obtain ⟨a,p⟩ := reverse_room (f.tree v) miss
  have m : last i ∈ (univ.image last).filter fun i => vertex f false i = v :=
    mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i),s.endpt i⟩
  exact ⟨a,_,mem_image_of_mem (late f v) m,short_before (s.linked i) a,p.le⟩

end
end Voronoi.LastLeaf
