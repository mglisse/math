import Voronoi.Schedules.Clock

/-!
# The visits to all neighbors follow the same branch
-/

namespace Voronoi.Schedules

open Finset
open scoped Classical
noncomputable section

variable {A F X : Type} {m i j t : ℕ} {p : Plan A F m}
variable {u v w : Copy A F} {z : A × F} {ξ η : Words A F}
variable [Fintype A]

def mirror (m i : ℕ) := if i < m then i else 2*m-1-i

theorem mirror_lt (h : i < 2*m) : mirror m i < m := by unfold mirror; split <;> omega

def stop (p : Plan A F m) (v : Copy A F) (i : ℕ) :=
  p.visit (base v) (mirror m i)

def reading (p : Plan A F m) (v : Copy A F) (i : ℕ) : Key :=
  key p (word v) (stop p v i) (if i < m then 0 else Fintype.card A + 2)

theorem before (p : Plan A F m) (v : Copy A F) (h : t < stop p v i) :
    reading p v i t = digit p (word v) t := by simp [reading,key,h.ne]

theorem sorted [AddCommGroup A] (a : mates p.lift u v) (b : mates p.lift u w)
    (l : i < j) (h : j < 2*m) : reading p v i < reading p w j := by
  have x := mirror_lt (l.trans h)
  have y := mirror_lt h
  have d (r) (g : r < stop p v i) (f : r < stop p w j) :
      reading p v i r = reading p w j r := by
    rw [before _ _ g,before _ _ f,
      digits_same a (g.trans_le (p.before_last _ x)),
      digits_same b (f.trans_le (p.before_last _ y))]
  have e (k : stop p v i ≤ stop p w j) : i < m := by
    by_contra n
    have l' : mirror m j < mirror m i := by unfold mirror; split_ifs <;> omega
    exact (not_lt_of_ge k) (p.separate (project b) (project a) l' x)
  have f (k : stop p w j ≤ stop p v i) : ¬ j < m := by
    intro n
    have l' : mirror m i < mirror m j := by unfold mirror; split_ifs <;> omega
    exact (not_lt_of_ge k) (p.separate (project a) (project b) l' y)
  rcases lt_trichotomy (stop p v i) (stop p w j) with q|q|q
  · refine ⟨stop p v i,fun r h => d r h (h.trans q),?_⟩
    rw [before _ _ q]
    simpa [reading,key,e q.le] using digit_pos p (word w) (stop p v i)
  · refine ⟨stop p v i,fun r h => d r h (h.trans_le q.le),?_⟩
    simp [reading,key,e q.le,f q.ge,q]
  · refine ⟨stop p w j,fun r h => d r (h.trans q) h,?_⟩
    rw [before _ _ q]
    simpa [reading,key,f q.le] using digit_small p (word v) (stop p w j)

end
end Voronoi.Schedules
