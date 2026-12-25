import Voronoi.TwinPaths.Extend

/-!
# The two extreme pieces determine opposite choices
-/

namespace Voronoi.TwinPaths

open Finset Agreement Synchrony
open scoped Classical
noncomputable section

variable {a b c d i j k l r s t u n m h p q H K M N : ℕ}
variable {f g x y : ℕ → ℕ} {R S : ℕ → ℕ → Prop}
open Repetition (row span row_low row_high)

theorem Touch.between (p : Touch a b c) (u : a ≤ d) (v : d ≤ c) :
    Touch a b d :=
  le_antisymm ((Nat.div_le_div_right v).trans (Eq.le p)) (Nat.div_le_div_right u)

theorem Touch.from_left (p : Touch a b c) (u : c ≤ d) (v : d ≤ a) :
    Touch a b d :=
  le_antisymm (Nat.div_le_div_right v) ((Eq.ge p).trans (Nat.div_le_div_right u))

theorem reach_first (r : Reaches m n f g) (x : Trace n h f)
    (j : m+1 < n) (p : Touch (f 0) (f (m+1)) (f (n-1)))
    (u : m+1 < a) (v : a+m+1 < n) :
    Touch (g a) (g (a+m+1)) (g 0) := by
  have xa := x.rise 0 (m+1) (by omega) j
  have xb := x.rise a (a+m+1) (by omega) v
  have e : f (a+m+1) ≤ f (n-1) := Spines.compare x.rise (by omega) (by omega)
  have w := (p.between (xa.le.trans ((x.rise _ _ u (by omega)).le.trans xb.le)) e)
  exact (r v (by omega : 0 < n) (Or.inl (by omega))).resolve_left
    (w.excludes xa xb (x.rise _ _ u (by omega)).le)

theorem reach_last (r : Reaches m n f g) (x : Trace n h f)
    (u : a+m+1 < b) (v : b+m+1 = n-1)
    (p : Touch (f b) (f (b+m+1)) (f 0)) :
    Touch (g a) (g (a+m+1)) (g (n-1)) := by
  have xa := x.rise a (a+m+1) (by omega) (by omega)
  have xb := x.rise b (b+m+1) (by omega) (by omega)
  have e : f 0 ≤ f a := Spines.compare x.rise (by omega) (by omega)
  refine (r (a:=a) (j:=n-1) (by omega) (by omega) (Or.inr (by omega))).resolve_left ?_
  intro w
  rw [← v] at w
  exact w.excludes xa xb (x.rise _ _ u (by omega)).le
    (p.from_left e (xa.le.trans (x.rise _ _ u (by omega)).le))

end
end Voronoi.TwinPaths
