import Voronoi.Synchrony.Together

/-!
# Ranking all interval ends in one coordinate
-/

namespace Voronoi.Synchrony

open Finset Repetition Exponent Exponent.Count
open scoped Classical
noncomputable section

variable {α β ι : Type} {a b c d e i j k l m n p q r s t h K D M : ℕ}
variable {A B : Finset ℕ}

def height (m h : ℕ) := 2*m + 2*h

theorem log_height (m : ℕ) : Short.Slow (fun h => Nat.log 2 (height m h)) := by
  refine ((Short.Slow.const (2*m+2)).add (Short.Slow.log.add (.const 1))).mono ?_
  intro h
  have p := Nat.lt_pow_succ_log_self (by decide : 1 < 2) h
  have a : 2*m+2 ≤ 2^(2*m+2) := Nat.lt_two_pow_self.le
  have t : height m h ≤ 2^(2*m+2 + (Nat.log 2 h+1)) := by
    rw [pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_right _ a)
    unfold height
    rw [add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by positivity)) (Nat.mul_le_mul_left _ p.le)
  exact (Nat.log_mono_right t).trans_eq (Nat.log_pow (by decide) _)

def loss (k b h : ℕ) := fees k b (height (5*b) h)

theorem loss_slow (k b : ℕ) : Short.Slow (loss k b) :=
  (((Short.Slow.const (5*b)).mul
    ((((log_height (5*b)).add (.const 1)).add (.const 1)).mul (.const 6))).pow b).pow k

variable [Fintype α] {F : α → α → Prop}

theorem size (a : Fintype.card α ≤ 2^h) :
    Fintype.card (Fin m × Edges F × Bool) ≤ 2^(height m h) := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,
    height,pow_add,mul_comm 2 h,pow_mul 2 h 2,sq]
  have r : Fintype.card (Edges F) ≤ 2^h*2^h :=
    (Fintype.card_subtype_le _).trans ((Fintype.card_prod ..).trans_le (Nat.mul_le_mul a a))
  rw [mul_comm _ 2,← mul_assoc,mul_comm m 2]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le r

end
end Voronoi.Synchrony
