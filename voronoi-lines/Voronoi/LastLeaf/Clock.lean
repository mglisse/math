import Voronoi.LastLeaf.Events

/-!
# The common reading at the start of a leaf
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

open Joint.Tree

def clock (g : Tree u) (i : ι) := g.pos false i - tie i * step ι (u i)

theorem clock_eq (g : Tree u) (l : u i = u j)
    (e : g.room (u i) i = g.room (u i) j) : clock g i = clock g j := by
  have p := g.before false le_rfl l.le (fun _ s => g.earlier s.le le_rfl l.le e)
  unfold clock pos
  rw [← l,part_succ,part_succ,p,digit,digit,e,if_pos rfl,if_pos l]
  ring

theorem clock_small (g : Tree u) (i : ι) : clock g i ≤ g.pos false i :=
  sub_le_self _ (mul_nonneg (tie_low i) (step_pos ι _).le)

theorem clock_order (g : Tree u) (e : clock g i < clock g j) :
    g.pos false i < g.pos false j := by
  by_contra! p
  have a := mul_le_mul_of_nonneg_right (tie_high i) (step_pos ι (u i)).le
  have r := e.trans_le (clock_small g j)
  unfold clock at r
  have b : dist (g.pos false i) (g.pos false j) ≤ 10 * step ι (u i) := by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr p)]
    linarith only [r,a,step_pos ι (u i)]
  obtain ⟨q,h⟩ := g.future false le_rfl b
  rcases q.eq_or_lt with l|l
  · exact e.ne (clock_eq g l h)
  exact (g.precedes false l h).not_ge p

theorem clock_strict (g : Tree u) (l : u i < u j)
    (e : g.room (u i) i = g.room (u i) j) : clock g i < clock g j := by
  have m := (g.descent false l e).1
  have x := mul_le_mul_of_nonneg_right (tie_high j) (step_pos ι (u j)).le
  refine lt_of_le_of_lt (clock_small g i) ?_
  unfold clock
  linarith only [m,x,smaller ι l.le,step_pos ι (u i)]

end
end Voronoi.LastLeaf
