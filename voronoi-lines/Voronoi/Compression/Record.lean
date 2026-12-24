import Voronoi.Compression.Fill

/-!
# The compressed records obey all three comparison rules
-/

namespace Voronoi.Compression

open Finset Log Log.Cut Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a : Bool} {e f g x y z : α}
variable {p q : Track α}

variable {c : Stamp h}

theorem order (u : Rich V h M c) (up : Uphill α h c) (s : Rules V S P p h M)
    (d : ∀ e ∈ S, stamp h p e = c) (k : Supported V S T P)
    (m : e ∈ T) (n : f ∈ T) (eq : V (!a) e = V (!a) f) (x : P e f) (l : i+4 ≤ h) :
    filled h p a i e < filled h p a i f := by
  have t : i < h := by omega
  have v := ((imitate (d _ (k.1 m)) (d _ (k.1 n))).sign (a:=a) t.le)
  by_cases b : high p a i e
  · rw [filled,filled,if_pos b,if_pos (v.mp b)]
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left
      (u.pair up s d k m n eq x b (by omega)) (by decide)) _
  · rw [filled,filled,if_neg b,if_neg (mt v.mpr b)]
    exact Nat.mul_lt_mul_of_pos_left (u.pair up s d k m n eq x
      (u.outer (d _ (k.1 m)) t b) l) (by decide)

theorem cross (u : Rich V h M c) (up : Uphill α h c) (s : Rules V S P p h M)
    (d : ∀ e ∈ S, stamp h p e = c) (z : Turn V S P a e f g) (l : i+5 ≤ h) :
    filled h p a (i+1) e < filled h p (!a) i g := by
  have y := u.agree (a:=!a) (d _ z.last) (d _ z.first) (show i < h by omega)
  rw [Bool.not_not] at y
  by_cases b : high p a (i+1) e
  · rw [filled,filled,if_pos b,if_pos (y.mpr b)]
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left
      (u.turn up s d z b (by omega)) (by decide)) _
  · rw [filled,filled,if_neg b,if_neg (mt y.mp b)]
    exact Nat.mul_lt_mul_of_pos_left (u.turn up s d z
      (u.outer (d _ z.first) (by omega) b) l) (by decide)

theorem compress (u : Rich V h M c) (up : Uphill α h c) (s : Rules V S P p h M)
    (d : ∀ e ∈ S, stamp h p e = c) (k : Supported V S T P) (l : n+4 ≤ h) :
    Rules V T P (filled h p) n (smaller h M) := by
  refine ⟨fun _ m a i t => cap s (k.1 m) (by omega) a,
    fun _ _ m q a eq i t => same s d (k.1 m) (k.1 q) eq (by omega),
    fun _ m a i t => grow u up (d _ (k.1 m)) s (k.1 m) a (by omega),
    fun _ m a i t => interlace u up (d _ (k.1 m)) s (k.1 m) a (by omega),
    fun _ _ m q a eq p i t => order u up s d k m q eq p (by omega),
    fun _ _ _ _ z i t => cross u up (s.sub k.1) (fun _ m => d _ (k.1 m)) z (by omega)⟩

end
end Voronoi.Compression
