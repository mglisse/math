import Voronoi.Joint.Walk

/-!
# Two traversals suffice even with arbitrary branching
-/

namespace Voronoi.Joint

open Finset Timeline Endpoint Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h : ℕ}
variable {u : ι → ℕ} {i j w : ι}

namespace Tree

variable [Fintype ι] [LinearOrder ι]
variable (f : Tree u) (d : Bool)

theorem either (a : u i < u j) : ∃ b, f.pos b i < f.pos b j := by
  by_cases q : f.room (u i) i = f.room (u i) j
  · exact ⟨false,f.precedes false a q⟩
  obtain ⟨k,l,m,n⟩ := f.different q
  have p : ∃ b, label b (f.room k i) < label b (f.room k j) := by
    rcases n.lt_or_gt with h|h
    · exact ⟨false,(label_lt false h).mpr rfl⟩
    · refine ⟨true,lt_of_le_of_ne (le_of_not_gt ?_) (fun e => n (label_inj _ e))⟩
      rw [label_lt true h]
      decide
  obtain ⟨b,w⟩ := p
  have r := f.branch b l (l.trans a.le) m w
  exact ⟨b,sub_pos.mp (lt_of_lt_of_le (mul_pos (by norm_num) (step_pos ι k)) r)⟩

/-- At time t a leaf lies before all the later marks of its room.
A directed interval from an earlier ancestor enters before this leaf. -/
theorem enters (a : u i < u w) (b : u w ≤ u j)
    (x : f.room (u i) i = f.room (u i) j) (y : f.room (u w) w = f.room (u w) j) :
    f.pos d i < f.pos d w := by
  exact f.precedes d a (x.trans (f.earlier a.le le_rfl b y).symm)

theorem by_time (s : f.room (min (u i) (u j)) i = f.room (min (u i) (u j)) j)
    (l : f.pos d i ≤ f.pos d j) : u i ≤ u j := by
  by_contra! h
  rw [min_eq_right h.le] at s
  exact (f.precedes d h s.symm).not_ge l

/-- Positions within a leaf are in the common tie order. -/
theorem local_order (a : u i = u j) (s : f.room (u i) i = f.room (u i) j)
    (l : i ≤ j) : f.pos d i ≤ f.pos d j := by
  rcases l.eq_or_lt with rfl|e
  · exact le_rfl
  · exact (f.one_leaf d a s e).le

end Tree

end
end Voronoi.Joint
