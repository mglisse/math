import Voronoi.Orchard.Columns

/-!
# A sequence of disjoint intervals with a proposal on both sides
-/

namespace Voronoi.Panels

open Finset Orchard Agreement
open scoped Classical
noncomputable section

variable {a b c d i j k l r s t u n m h p q M : ℕ} {A B : Finset ℕ}
variable {v w : View} {F G H : Rule}

def Both (v w : View) (i j : ℕ) :=
  (∃ x, i ≤ x ∧ x ≤ j ∧ v.active x) ∧ (∃ y, i ≤ y ∧ y ≤ j ∧ w.active y)

structure Rows (v w : View) (a b n : ℕ) where
  l : ℕ → ℕ
  u : ℕ → ℕ
  low : ∀ i < n, a ≤ l i
  high : ∀ i < n, u i ≤ b
  both : ∀ i < n, Both v w (l i) (u i)
  next : ∀ i, i+1 < n → u i < l (i+1)

namespace Rows

variable (R : Rows v w a b n)

theorem inside (h : i < n) : R.l i ≤ R.u i := by
  obtain ⟨_,x,y,_⟩ := (R.both i h).1
  exact x.trans y

include R in
theorem order (p : 0 < n) : a ≤ b :=
  (R.low _ p).trans ((R.inside p).trans (R.high _ p))

theorem left {t : ℕ} (h : i ≤ j) (q : j < n) (p : t ≤ R.l i) : t ≤ R.l j := by
  induction j, h using Nat.le_induction with
  | base => exact p
  | succ j _ ih =>
    exact (ih (by omega)).trans ((R.inside (by omega : j < n)).trans (R.next j q).le)

theorem right (h : i ≤ j) (q : j < n) : R.u i ≤ R.u j := by
  rcases h.eq_or_lt with rfl|e
  · exact le_rfl
  · exact (R.left e q (R.next i (by omega)).le).trans (R.inside q)

def swap : Rows w v a b n where
  l := R.l
  u := R.u
  low := R.low
  high := R.high
  both i h := (R.both i h).symm
  next := R.next

end Rows

end
end Voronoi.Panels
