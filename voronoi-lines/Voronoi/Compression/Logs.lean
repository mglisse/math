import Voronoi.Compression.Spans

/-!
# Logarithms with a linear correction
-/

namespace Voronoi.Compression

open Finset Log Log.Cut Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a : Bool} {e f g x y z : α}
variable {p q : Track α}

def score (h : ℕ) (p : Track α) (a : Bool) (i : ℕ) (e : α) :=
  Nat.log 2 (span p a i e) + 3*(h-i)

theorem log_four (a : 0 < n) (l : 16*n < m) : Nat.log 2 n + 4 ≤ Nat.log 2 m := by
  apply (Nat.le_log_iff_pow_le (by decide) (by omega : m ≠ 0)).mpr
  rw [pow_add]
  have := Nat.pow_log_le_self 2 a.ne'
  omega

theorem log_three (l : n < 3*m) : Nat.log 2 n ≤ Nat.log 2 m + 2 := by
  have t := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  rw [Nat.succ_eq_add_one,pow_add] at t
  rcases eq_or_ne n 0 with rfl|a
  · simp
  rw [← Nat.lt_succ_iff]
  apply (Nat.log_lt_iff_lt_pow (by decide) a).mpr
  rw [Nat.succ_eq_add_one,add_assoc,pow_add]
  omega

theorem score_bound (s : Rules V S P p h M) (m : e ∈ S) (l : i < h) (a : Bool) :
    score h p a i e ≤ Nat.log 2 M + 3*h :=
  Nat.add_le_add (Nat.log_mono_right (span_bound s m l a))
    (Nat.mul_le_mul_left _ (Nat.sub_le ..))

theorem score_same (s : Rules V S P p h M) (m : e ∈ S) (n : f ∈ S)
    (u : V a e = V a f) (l : i < h) : score h p a i e = score h p a i f := by
  rw [score,score,span_same s m n u l]

variable {c : Stamp h}

/-- The two scores on opposite sides at successive indices. -/
theorem Rich.edge (u : Rich V h M c) (up : Uphill α h c) (d : stamp h p e = c)
    (s : Rules V S P p h M) (m : e ∈ S) (b : high p (!a) i e) (l : i+3 ≤ h) :
    score h p a i e < score h p (!a) (i+1) e := by
  have y := u.alternate d (show i < h by omega) b
  have t := u.comparable up d s m b (by omega)
  have w := u.comparable up d s m y l
  have g := u.fast up d (i:=i+1) l
  have j := log_four (show 0 < span p a i e by omega)
    (show 16*span p a i e < span p (!a) (i+1) e by omega)
  unfold score
  omega

theorem Rich.turn (u : Rich V h M c) (up : Uphill α h c) (s : Rules V S P p h M)
    (d : ∀ e ∈ S, stamp h p e = c) (z : Turn V S P a e f g)
    (b : high p a i e) (l : i+3 ≤ h) : score h p a (i+1) e < score h p (!a) i g := by
  have t : i < h := by omega
  have y {x} (m : x ∈ S) := u.alternate (d _ m) t
    (((imitate (d _ z.first) (d _ m)).sign t.le).mp b)
  have more := u.alternate (d _ z.first) (show i+1 < h by omega) (y z.first)
  rw [Bool.not_not] at more
  have v := last_increment s z (show i+1 < h by omega) more (y z.middle) (y z.last)
  have w := u.comparable up (d _ z.first) s z.first (y z.first) l
  have x := u.comparable up (d _ z.last) s z.last (a:=!a)
    (by simpa using ((imitate (d _ z.first) (d _ z.last)).sign (a:=a) t.le).mp b)
    (show i+2 ≤ h by omega)
  have j := log_three (show span p a (i+1) e < 3*span p (!a) i g by omega)
  unfold score
  omega

end
end Voronoi.Compression
