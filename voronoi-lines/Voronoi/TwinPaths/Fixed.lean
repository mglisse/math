import Voronoi.TwinPaths.Direction

/-!
# Fixed anchors for all the interior pieces
-/

namespace Voronoi.TwinPaths

open Finset Agreement Synchrony
open scoped Classical
noncomputable section

variable {a b c d i j k l r s t u n m h p q H K M N : ℕ}
variable {f g x y : ℕ → ℕ} {R S : ℕ → ℕ → Prop}
open Repetition (row span row_low row_high)

def start (m j : ℕ) := j*(m+2)
def size (k m : ℕ) := start m (k+2)

theorem later {i j : ℕ} (u : i < j) : start m i + m + 1 < start m j := by
  have t := Nat.mul_le_mul_right (m+2) u
  rw [Nat.succ_mul] at t
  unfold start
  omega

theorem end_size (k m : ℕ) : start m (k+1)+m+1 = size k m - 1 := by
  unfold size start
  rw [Nat.add_mul k 1,Nat.add_mul k 2,one_mul,two_mul]
  omega

theorem size_lt (k m : ℕ) : m+1 < size k m := by
  have v := later (m:=m) (show 0 < k+2 by omega)
  simpa only [size,start,zero_mul,zero_add] using v

theorem fixed (k m : ℕ) (r : Reaches m (size k m) f g)
    (x : Trace (size k m) h f) (y : Trace (size k m) l g)
    (p : Touch (f 0) (f (m+1)) (f (size k m-1))) (u : 0 < k) :
    TwoFans (size k m) k h l f g := by
  have j := size_lt k m
  have e := end_size k m
  have t : m+1 < start m (k+1) := by
    simpa [start] using later (m:=m) (show 0 < k+1 from Nat.lt_succ_of_lt u)
  have last := reach_first r x j p t (by omega)
  refine ⟨size k m-1,by omega,0,by omega,fun i => start m (i.val+1),
    fun i => start m (i.val+1)+m+1,?_,fun i j t => later (Nat.succ_lt_succ t)⟩
  intro i
  have a : m+1 < start m (i.val+1) := by
    simpa [start] using later (m:=m) (show 0 < i.val+1 by omega)
  have z := later (m:=m) (show i.val+1 < k+1 from Nat.succ_lt_succ i.isLt)
  have w : start m (i.val+1)+m+1 < size k m := by omega
  have l := reach_last r.swap y z e last
  have q := reach_first r x j p a w
  have t : start m (i.val+1) < start m (i.val+1)+m+1 := by omega
  exact ⟨t,w,l.hits (x.rise _ _ t w) (x.same _ _ t w),
    q.hits (y.rise _ _ t w) (y.same _ _ t w)⟩

end
end Voronoi.TwinPaths
