import Voronoi.TwinPaths.Traces

/-!
# Paths in the interior of a piece
-/

namespace Voronoi.TwinPaths

open Finset Agreement Synchrony
open scoped Classical
noncomputable section

variable {a b c d i j k l r s t u n m h p q H K M N : ℕ}
variable {f g x y : ℕ → ℕ} {R S : ℕ → ℕ → Prop}
open Repetition (row span row_low row_high)

def Step (m k : ℕ) :=
  ∀ ⦃h l : ℕ⦄ ⦃f g : ℕ → ℕ⦄, Trace m h f → Trace m l g → TwoFans m k h l f g

def inside (a i : ℕ) := a+1+i

theorem interior (w : a+m+1 < n) :
    Rising m (inside a) ∧ (∀ i < m, inside a i < n) ∧
      ∀ i < m, a < inside a i ∧ inside a i < a+m+1 := by
  unfold Rising inside
  refine ⟨?_,?_,?_⟩ <;> intros <;> omega

theorem Trace.center (x : Trace n h f) (w : a+m+1 < n) (r : i < m) :
    Touch (f a) (f (a+m+1)) (f (inside a i)) := by
  obtain ⟨_,u,v⟩ := interior w
  exact Touch.middle (x.rise a _ (by omega) w) (x.rise _ _ (v _ r).1 (u _ r)).le
    (x.rise _ _ (v _ r).2 w).le

theorem Trace.before (x : Trace n h f) (w : a+m+1 < n) (r : i < m) (t : j < a)
    (z : ¬Touch (f a) (f (a+m+1)) (f j)) :
    Hits h (f (inside a i)) (f j) (f a) :=
  outside_left (x.center w r) (x.rise _ _ t (by omega)).le
    (x.rise a _ (by omega) w) (x.same a _ (by omega) w) z

theorem Trace.after (x : Trace n h f) (w : a+m+1 < n) (r : i < m) (t : a+m+1 < j)
    (u : j < n) (z : ¬Touch (f a) (f (a+m+1)) (f j)) :
    Hits h (f (inside a i)) (f (a+m+1)) (f j) :=
  outside_right (x.center w r) (x.rise _ _ t u).le
    (x.rise a _ (by omega) w) (x.same a _ (by omega) w) z

end
end Voronoi.TwinPaths
