import Voronoi.Panels.Double

/-!
# The two recursive lengths
-/

namespace Voronoi.Panels

open Finset Orchard Agreement
open scoped Classical
noncomputable section

variable {a b c d i j k l r s t u n m h p q M : ℕ} {A B : Finset ℕ}
variable {v w : View} {F G H : Rule}

def ask (n : ℕ) := 2*(2*n+1)+3

def mixed : ℕ → ℕ
  | 0 => 3
  | r+1 => ask (groups r * (Agreement.length r * mixed r))

def all : ℕ → ℕ
  | 0 => 3
  | r+1 => ask (groups r * (Agreement.length r * (mixed r * all r)))

theorem mixed_pos (r : ℕ) : 0 < mixed r := by
  cases r with
  | zero => decide
  | succ r => rw [mixed,ask]; omega

theorem all_pos (r : ℕ) : 0 < all r := by
  cases r with
  | zero => decide
  | succ r => rw [all,ask]; omega

def partly (r : ℕ) := groups r * (Agreement.length r * mixed r)
def fully (r : ℕ) := groups r * (Agreement.length r * (mixed r * all r))

theorem partly_pos (r : ℕ) : 0 < partly r :=
  Nat.mul_pos (by unfold groups; omega) (Nat.mul_pos (length_pos _) (mixed_pos _))

theorem fully_pos (r : ℕ) : 0 < fully r :=
  Nat.mul_pos (by unfold groups; omega) (Nat.mul_pos (length_pos _)
    (Nat.mul_pos (mixed_pos _) (all_pos _)))

theorem first (h : Meet F (Agreement.cuts r M) M (mixed r)) (z : b ≤ M)
    (R : Rows v w a b (partly r)) (P : Panel v F (Agreement.cuts r M) r a)
    (H : Fixed w (Agreement.cuts r M) a b) : Contact v w a b :=
  one_side h (basic M r) (mixed_pos _) (length_pos _) R z P H

theorem second (h : Meet F (Agreement.cuts r M) M (mixed r))
    (l : Meet F F M (all r)) (z : b ≤ M) (R : Rows v w a b (fully r))
    (P : Panel v F (Agreement.cuts r M) r a)
    (Q : Panel w F (Agreement.cuts r M) r a) : Contact v w a b :=
  two_sides l h (basic M r) (all_pos _) (mixed_pos _) (length_pos _) R z P Q

end
end Voronoi.Panels
