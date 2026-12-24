import Voronoi.Alternation.Crossing

/-!
# Crossing intervals exclude fast walks of every order
-/

namespace Voronoi.Alternation

open Fast Compression Finset Log Log.Cut Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a : Bool} {e f g x y z : α}
variable {c : α → ℕ} {v w : α → β} {p : α → ℝ} {B : Measure β h}
variable {U W : Finset ι} {N : ℕ}

open Exponent Exponent.Count

def positions (u : Fit B v w S T p) (simple : SimplePair v w S)
    (r : ∀ e ∈ S, Cross B (v e) (w e)) :
    Positions (roles v w) S (tint B v w) where
  z := spot p
  endAt := tip B v w
  reflect a e := by cases a <;> simp [spot]
  inside e m a := by
    cases a
    · exact (u.left.inside e m).2
    · exact neg_lt_neg (u.right.inside e m).1
  same a e f eq := by
    cases a
    · exact congrArg (fun y => (B.L y).r) eq
    · exact congrArg (fun y => -(B.R y).l) eq
  distinct e f m n a ne := by
    cases a
    · exact fun eq => ne (u.inj m n eq)
    · exact fun eq => ne (u.inj m n (neg_injective eq))
  extend a e f m n eq l := by
    cases a
    · exact u.first simple m n eq (r _ n) l
    · exact neg_le_neg (u.second simple n m eq.symm (r _ n) (neg_lt_neg_iff.mp l))
  wider _ _ _ m _ := longer (r _ m)
  separate _ _ _ _ _ m n y t := beyond u (r _ y) m n t

theorem clear (u : Fit B v w S T p) (simple : SimplePair v w S)
    (r : ∀ e ∈ S, Cross B (v e) (w e)) (n : ℕ) :
    Fast.Proper (roles v w) S (tint B v w) n (2^h) := by
  apply (positions u simple r).clear
  intro e _
  exact (Nat.sub_le ..).trans (B.bound _ (B.left _).2).le

end
end Voronoi.Alternation
