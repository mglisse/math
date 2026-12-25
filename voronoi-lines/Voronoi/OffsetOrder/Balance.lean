import Voronoi.OffsetOrder.Extend

/-!
# Interlacing of both endpoint sequences
-/

namespace Voronoi.OffsetOrder

open Finset Fast
open scoped Classical
noncomputable section

variable {β : Type} {S T E : Finset (β × β)} {a : Bool}
variable {x y u v w b d z g i j : β} {e f k : β × β} {m n h r : ℕ}
variable {D : Ranges β}

variable (s : Tests D S)
include s

theorem balance (p : Arm ends S (Increasing D) e a n f)
    (q : Arm ends S (Increasing D) e (!a) n k) (t : role a n = false) :
    Balanced D S f k := by
  induction n generalizing f k a with
  | zero =>
    rw [p.zero,q.zero]
    exact .start p.root
  | succ n ih =>
    obtain ⟨l,u,b,c⟩ := p.prev
    obtain ⟨r,v,d,j⟩ := q.prev
    rw [toggle] at t
    have h : role a n = true := by simpa using t
    rw [h] at b
    rw [opposite,t] at d
    have y := ih v (by simpa using u) (by rwa [opposite])
    exact y.extend s v.last u.last p.last b c q.last d j

theorem advance (p : Arm ends S (Increasing D) e a n f)
    (q : Arm ends S (Increasing D) e (!a) (n+1) k) : Ahead D f k := by
  obtain ⟨l,v,d,j⟩ := q.prev
  rw [opposite] at d
  cases h : role a n with
  | false =>
    rw [h] at d
    exact (balance s p v h).row_gain s q.last d j
  | true =>
    rw [h] at d
    exact (balance s v (by simpa using p) (by rw [opposite,h]; rfl)).column_gain s q.last d j

end
end Voronoi.OffsetOrder
