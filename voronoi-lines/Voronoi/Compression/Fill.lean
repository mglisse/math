import Voronoi.Compression.Comparisons

/-!
# Complete the alternating records at each vertex

At index i, use the outer interval at i+1 if it is available, and
the outer interval at i+2 otherwise. The low bit breaks ties.
-/

namespace Voronoi.Compression

open Finset Log Log.Cut Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a : Bool} {e f g x y z : α}
variable {p q : Track α}

def filled (h : ℕ) (p : Track α) : Track α := fun a i e =>
  if high p a i e then 2*score h p a (i+1) e + 1 else 2*score h p a (i+2) e

def smaller (h M : ℕ) := 2*(Nat.log 2 M+3*h) + 1

variable {c : Stamp h}

theorem cap (s : Rules V S P p h M) (m : e ∈ S) (l : i+3 ≤ h) (a : Bool) :
    filled h p a i e ≤ smaller h M := by
  have y := score_bound s m (show i+1 < h by omega) a
  have z := score_bound s m (show i+2 < h by omega) a
  unfold filled smaller
  split <;> omega

theorem same (s : Rules V S P p h M) (d : ∀ e ∈ S, stamp h p e = c)
    (m : e ∈ S) (n : f ∈ S) (eq : V a e = V a f) (l : i+3 ≤ h) :
    filled h p a i e = filled h p a i f := by
  simp only [filled,(imitate (d _ m) (d _ n)).sign (a:=a) (show i ≤ h by omega),
    score_same s m n eq (show i+1 < h by omega),score_same s m n eq (show i+2 < h by omega)]

theorem grow (u : Rich V h M c) (up : Uphill α h c) (d : stamp h p e = c)
    (s : Rules V S P p h M) (m : e ∈ S) (a : Bool) (l : i+5 ≤ h) :
    filled h p a i e < filled h p a (i+1) e := by
  have t : i < h := by omega
  by_cases b : high p a i e
  · have x := u.alternate d t b
    have y := x.side
    rw [Bool.not_not] at y
    have z := u.twice up d s m x l
    rw [filled,filled,if_pos b,if_neg y]
    omega
  · rw [filled,filled,if_neg b,if_pos (u.outer d t b)]
    exact Nat.lt_succ_self _

theorem interlace (u : Rich V h M c) (up : Uphill α h c) (d : stamp h p e = c)
    (s : Rules V S P p h M) (m : e ∈ S) (a : Bool) (l : i+5 ≤ h) :
    filled h p a i e < filled h p (!a) (i+1) e := by
  have t : i < h := by omega
  have r : i+1 < h := by omega
  by_cases b : high p a i e
  · have x := u.alternate d t b
    have y := u.edge up d s m x (by omega)
    rw [filled,filled,if_pos b,if_pos x]
    omega
  · have x := u.outer d t b
    have y := u.edge up d s m (u.alternate d r x) l
    rw [filled,filled,if_neg b,if_neg x.side]
    exact Nat.mul_lt_mul_of_pos_left y (by decide)

end
end Voronoi.Compression
