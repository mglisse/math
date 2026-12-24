import Voronoi.Extremes.Price

/-!
# A linear number of layers in the fast walk order and the exception bound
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

open Towers

theorem cost_bound (b : ℕ) (s : M ≤ tower r) :
    cost b r M ≤ 2^2^((r+1)*(12*b+950)) := by
  have t : Pace.cost 1 r M ≤ 2^((r+1)*916) :=
    Wages.cost_bound 1 (s.trans (Nat.le_mul_of_pos_left _ (by decide)))
  let i := b+(r+1)*916
  have v : b * Pace.cost 1 r M + 1 ≤ 2^i := by
    unfold i
    rw [pow_add]
    exact (Nat.mul_le_mul_left b t).trans_lt
      (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity))
  have g : b * Pace.cost 1 r M + 1 ≤ 2^2^i :=
    v.trans (Nat.pow_le_pow_right (by decide) Nat.lt_two_pow_self.le)
  refine (fee_le (by unfold i; omega) g (Pace.length r)).trans ?_
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  rw [Pace.length_eq]
  unfold i
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul]
  nlinarith

theorem uniform {D : Fin b → α → ℕ} (s : M ≤ tower r)
    (many : 16*(11*r+2)*k < b)
    (test : Safe V E univ D (22*r+5) k (11*r+1) M) :
    E.card ≤ 2^2^((r+1)*(12*b+950)) *
      ((E.image (V false)).card + (E.image (V true)).card) := by
  have t : Safe V E univ D (size r) k (Pace.length r) M := by
    rw [size,tested,Pace.length_eq,show 2*(11*r+1)+3 = 22*r+5 by omega]
    exact test
  have y := count t (by rwa [layers,required,Pace.length_eq,card_univ,Fintype.card_fin])
  rw [Fintype.card_fin] at y
  exact y.trans (Nat.mul_le_mul_right _ (cost_bound b s))

end
end Voronoi.Extremes
