import Voronoi.Extremes.Bound

/-!
# One subdivision adds only a linear term to the second logarithm
-/

namespace Voronoi.Extremes

open Finset Fast Homogeneous Cohesion Terminals
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}
variable {lo hi : Bool → α → α} {Y : Bool → α → Finset α} {L : Bool → Finset ι}
variable {δ : Type} {Z : Bool → α → δ}

theorem scale (l : b ≤ i) :
    2 + (3+2*b+2^i)*2^b ≤ 2^(i+(b+3)) := by
  have t := Nat.lt_two_pow_self (n:=i)
  have w : 0 < 2^b := by positivity
  have g : 3 + 2*b + 2^i + 2 ≤ 8*2^i := by omega
  have z := Nat.mul_le_mul_right (2^b) g
  rw [Nat.add_mul] at z
  rw [pow_add,pow_add]
  rw [show 2^i * (2^b * (2:ℕ)^3) = 8*2^i*2^b by ring]
  omega

theorem price (l : b ≤ i) (w : d ≤ 2^2^i) :
    loss b d + 1 ≤ 2^2^(i+(b+3)) := by
  let a := 4 * (2^b*2^b*d)
  have y : a ≤ 2^(2+2*b+2^i) := by
    rw [pow_add,pow_add,two_mul,pow_add]
    unfold a
    rw [show (2:ℕ)^2 = 4 by decide, Nat.mul_assoc]
    simp only [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ w))
  have x : a + 1 ≤ 2^(3+2*b+2^i) := by
    rw [show 3 + 2*b + 2^i = 2+2*b+2^i+1 by omega,pow_succ]
    have p : 0 < 2^(2+2*b+2^i) := by positivity
    omega
  have t := Nat.pow_le_pow_left x (2^b)
  rw [←pow_mul] at t
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (scale l))
  rw [pow_add,show (2:ℕ)^2 = 4 by decide]
  have z : 0 < 2^((3+2*b+2^i)*2^b) := by positivity
  change 2*(a+1)^(2^b)+1 ≤ _
  omega

theorem raise (l : b ≤ i) (w : d+1 ≤ 2^2^i) (n : ℕ) :
    Terminals.cost b d n + 1 ≤ 2^2^(i+n*(b+3)) := by
  induction n with
  | zero => simpa [Terminals.cost] using w
  | succ n ih =>
    rw [Nat.succ_mul,←Nat.add_assoc]
    exact price (l.trans (Nat.le_add_right ..)) ih

theorem fee_le (l : b ≤ i) (w : b*d+1 ≤ 2^2^i) (h : ℕ) :
    fee b h d ≤ 2^2^(i+(h+2)*(b+3)) := by
  have q := raise l w (h+1)
  have z := price (l.trans (Nat.le_add_right _ ((h+1)*(b+3)))) ((Nat.le_succ _).trans q)
  rw [show (h+2)*(b+3) = (h+1)*(b+3)+(b+3) by ring,←Nat.add_assoc]
  exact (Nat.le_succ _).trans z

end
end Voronoi.Extremes
