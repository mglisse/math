import Voronoi.Dates.Order

/-!
# All annuli after the first read the forward order
-/

namespace Voronoi.Dates

open Finset Exponent Exponent.Count Timeline
open scoped Classical
noncomputable section

variable {α β : Type} [Fintype α] [LinearOrder α]
variable {M : Finset (Finset α)} {H : Finset (α × α)}
variable {r : Finset α → ℕ} {s : Finset α → β}
variable {i j k t u n m b D : ℕ} {A : Annuli (b+1) 3}

def At (A : Annuli (b+1) 3) (i : ℕ) (p : Fin (b+1)) (j : ℕ) :=
  dist (day j) (day i) ∈ Set.Icc (A.lo p) (A.hi p)

theorem later {p : Fin b} (a : At A i 0 k) (v : At A i p.succ j) :
    day i < dist (day j) (day i) := by
  have pos := (A.lo_pos 0).trans_le a.1
  linarith only [pos,lower pos,a.2,v.1,A.gaps (Fin.succ_pos p)]

theorem ordered {p q : Fin b} (a : At A i 0 k) (e : p < q)
    (v : At A i p.succ t) (u : At A i q.succ j) : t < j := by
  have lt : dist (day t) (day i) < dist (day j) (day i) := by
    linarith only [(A.lo_pos _).trans_le v.1,v.2,u.1,A.gaps (Fin.succ_lt_succ_iff.mpr e)]
  rw [Real.dist_eq,Real.dist_eq,abs_of_pos (sub_pos.mpr (mono (right (later a v)))),
    abs_of_pos (sub_pos.mpr (mono (right (later a u))))] at lt
  exact mono.lt_iff_lt.mp (by linarith only [lt])

end
end Voronoi.Dates
