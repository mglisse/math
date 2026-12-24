import Voronoi.Dash.Reserve

/-!
# It suffices to compare one number at the endpoint that has changed
-/

namespace Voronoi.Dash

open Finset Fast Compression Chase Sprint
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T U W : Finset α}
variable {P Q : α → α → Prop} {a : Bool} {e f g x y z u v w : α}
variable {c : α → ℕ} {p q : Track α} {Z : Bool → ℕ → α → α}
variable {C : Stamp h}
variable {B : Bool → α → ℕ}

structure Ends (V : Bool → α → β) (U : Finset α) (P : α → α → Prop)
    (B : Bool → α → ℕ) (k M : ℕ) : Prop where
  cap : ∀ ⦃e⦄, e ∈ U → ∀ a, B a e ≤ M
  same : ∀ ⦃e f a⦄, e ∈ U → f ∈ U → V a e = V a f → B a e = B a f
  face : ∀ ⦃e f a n⦄, Face V U P n a e f → n ≤ k → B a e < B a f

def addEnds (B : Bool → α → ℕ) (e : α) := B false e + B true e

theorem total_at (B : Bool → α → ℕ) (e : α) (a : Bool) :
    addEnds B e = B a e + B (!a) e := by
  cases a <;> simp [addEnds,add_comm]

theorem Ends.greater (d : Ends V U P B k M) (l : Face V U P n a e f)
    (t : n ≤ k) : addEnds B e < addEnds B f := by
  rw [total_at B e a,total_at B f a]
  apply Nat.add_lt_add_of_lt_of_le (d.face l t)
  cases n with
  | zero => exact (d.same l.left l.right l.zero.keep).le
  | succ n =>
    obtain ⟨x,y,b,m,r⟩ := l.prev
    rw [←d.same m.old m.new m.keep,←d.same r.old r.new r.keep]
    exact (d.face b (by omega)).le

theorem Ends.clear (d : Ends V U P B k M) : Clear V U P (addEnds B) k (2*M) := by
  refine ⟨fun _ m => (Nat.add_le_add (d.cap m false) (d.cap m true)).trans_eq (two_mul _).symm,
    ?_,fun _ _ _ _ _ t l r => d.greater (.of_arms l r) t⟩
  intro a e f m n eq x
  have v : Arm V U P e (!(!a)) 1 f := by
    rw [Bool.not_not]
    exact .step m eq x (.start n)
  exact d.greater (.of_arms (.start (a:=!a) m) v) (Nat.zero_le _)

end
end Voronoi.Dash
