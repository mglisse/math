import Voronoi.Wages.Counts

/-!
# A constant multiplier for each logarithm
-/

namespace Voronoi.Wages

open Finset Towers Ledger Pace Log.Cut Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {a b k n m i j t h s r M A B N : ℕ}
open Repetition (bits)

theorem size_formula (r : ℕ) : Pace.size r = (6*3^12)^r * 1188 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Pace.size,test_ratio,ih,@Nat.pow_succ' (6*3^12) r,mul_assoc (6*3^12) _ 1188]

theorem layer_formula (k r : ℕ) : Pace.layers k r = ratio^r * (36*36*k) := by
  induction r with
  | zero => rw [pow_zero,one_mul]; rfl
  | succ r ih => rw [Pace.layers,layer_ratio,ih,Nat.pow_succ',mul_assoc ratio]

variable {X : Type} {B f g : X → ℕ}

theorem size_cost (s : Poly B (fun x => 2^(f x))) :
    Poly B (fun x => Pace.size (f x)) := by
  simp only [size_formula]
  exact (s.exp_base _).mul (.const _)

theorem layer_cost (a : Poly B g) (s : Poly B (fun x => 2^(f x))) :
    Poly B (fun x => Pace.layers (g x) (f x)) := by
  simp only [layer_formula]
  exact (s.exp_base _).mul ((Poly.const _).mul a)

end
end Voronoi.Wages
