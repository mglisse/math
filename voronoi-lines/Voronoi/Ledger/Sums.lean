import Voronoi.Ledger.Growth

/-!
# Changes of base and bounded sums
-/

namespace Voronoi.Ledger

open Finset Repetition
open scoped Classical
noncomputable section

variable {X : Type} {B W f g l : X → ℕ}
variable {a b c d k h n m j i r s t : ℕ}

variable {Y : Type}

theorem Poly.pre (a : Poly B f) (p : Y → X) :
    Poly (fun y => B (p y)) (fun y => f (p y)) := by
  obtain ⟨k,h⟩ := a
  exact ⟨k,fun y => h (p y)⟩

theorem Poly.log_of_exp (a : Poly B (fun x => 2^(f x))) : Poly B f :=
  a.mono fun _ => Nat.lt_two_pow_self.le

theorem Poly.exp_base (a : Poly B (fun x => 2^(f x))) (k : ℕ) :
    Poly B (fun x => k^(f x)) := by
  refine (a.pow k).mono fun x => ?_
  rw [←pow_mul,mul_comm (f x),pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

theorem Poly.sum {U : Y → X → ℕ} (T : Finset Y) (a : ∀ y ∈ T, Poly B (U y)) :
    Poly B (fun x => ∑ y ∈ T, U y x) := by
  induction T using Finset.induction_on with
  | empty => simpa only [sum_empty] using (Poly.const (B:=B) 0)
  | @insert y T p ih =>
    simp only [sum_insert p]
    exact (a y (mem_insert_self ..)).add (ih fun _ m => a _ (mem_insert_of_mem m))

theorem Poly.maximum (a : Poly B f) (b : Poly B g) : Poly B (fun x => max (f x) (g x)) :=
  (a.add b).mono fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..)

end
end Voronoi.Ledger
