import Voronoi.Panels.Rows

/-!
# Consecutive blocks and their spans
-/

namespace Voronoi.Panels

open Finset Orchard Agreement
open scoped Classical
noncomputable section

variable {a b c d i j k l r s t u n m h p q M : ℕ} {A B : Finset ℕ}
variable {v w : View} {F G H : Rule}

namespace Rows

variable (R : Rows v w a b (n*m))

theorem bound (h : i < n) (q : j < m) : i*m+j < n*m :=
  (Nat.add_lt_add_left q _).trans_le (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h)

def slice (h : i < n) (_p : 0 < m) :
    Rows v w (R.l (i*m)) (R.u (i*m+(m-1))) m where
  l j := R.l (i*m+j)
  u j := R.u (i*m+j)
  low j q := R.left (Nat.le_add_right ..) (bound h q) le_rfl
  high j q := R.right (Nat.add_le_add_left (by omega : j ≤ m-1) _) (bound h (by omega))
  both j q := R.both _ (bound h q)
  next j q := R.next _ (bound h q)

def block (p : 0 < m) : Rows v w a b n where
  l i := R.l (i*m)
  u i := R.u (i*m+(m-1))
  low i h := R.low _ (bound h p)
  high i h := R.high _ (bound h (by omega))
  both i h := by
    have t := R.right (i := i*m) (j := i*m+(m-1)) (by omega) (bound h (by omega))
    obtain ⟨⟨x,d,e,f⟩,⟨y,g,j,k⟩⟩ := R.both _ (bound h p)
    exact ⟨⟨x,d,e.trans t,f⟩,⟨y,g,j.trans t,k⟩⟩
  next i h := by
    have q : i*m+(m-1)+1 = (i+1)*m := by rw [Nat.succ_mul]; omega
    rw [← q]
    exact R.next _ (by rw [q]; exact bound h p)

end Rows

end
end Voronoi.Panels
