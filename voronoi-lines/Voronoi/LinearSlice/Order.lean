import Voronoi.LinearSlice.Strip

/-!
# A sign at each intermediate vertical gives both local rules
-/

namespace Voronoi.LinearSlice

open Set Exponent
open scoped Classical
noncomputable section

variable {A B : Set ℂ} {a b c d x y : ℂ} {p q h z : ℝ}

/-- A path may return to a vertical many times. The condition on
each endpoint vertical and each marked vertical covers every visit. -/
def EndsAt (A : Set ℂ) (c : ℂ) := ∀ w ∈ A, w.re = c.re → w = c

structure Arc (A : Set ℂ) (a b : ℂ) : Prop where
  joined : JoinedIn A a b
  first : EndsAt A a
  last : EndsAt A b

def Mark (A : Set ℂ) (c : ℂ) (s : Bool) :=
  ∀ w ∈ A, w.re = c.re → if s then c.im ≤ w.im else w.im ≤ c.im

def Over (A B : Set ℂ) (p : ℝ) :=
  ∀ x ∈ A, ∀ y ∈ B, x.re = p → y.re = p → y.im < x.im

def Above (A B : Set ℂ) (p : ℝ) (s : Bool) :=
  if s then Over A B p else Over B A p

variable {s t : Bool}

theorem Mark.above (m : Mark A c s) (endpt : EndsAt B c) (d : Disjoint A B) :
    Above A B c.re s := by
  have cmp (x) (hx : x ∈ A) (y) (hy : y ∈ B) (a : x.re = c.re) (b : y.re = c.re) :
      if s then y.im < x.im else x.im < y.im := by
    have ne : x.im ≠ y.im := fun eq =>
      Set.disjoint_left.mp d hx ((Complex.ext (a.trans b.symm) eq).symm ▸ hy)
    have h := m x hx a
    have e := endpt y hy b
    subst y
    cases s
    · exact lt_of_le_of_ne h ne
    · exact lt_of_le_of_ne h ne.symm
  cases s
  · exact fun _ hy _ hx b a => cmp _ hx _ hy a b
  · exact cmp

theorem consistent (f : Arc A a b) (g : Arc B c d) (disj : Disjoint A B)
    (w : p < q) (a₀ : a.re ≤ p) (b₁ : q ≤ b.re) (c₀ : c.re ≤ p) (d₁ : q ≤ d.re)
    (l : Above A B p s) (r : Above A B q t) : s = t := by
  cases s <;> cases t <;> simp only [Above, Bool.false_eq_true, if_false, if_true] at l r
  · rfl
  · exact (order g.joined f.joined disj.symm w c₀ d₁ a₀ b₁ l (fun x z y h c d => r y h x z d c)).elim
  · exact (order f.joined g.joined disj w a₀ b₁ c₀ d₁ l (fun x z y h c d => r y h x z d c)).elim
  · rfl

theorem nested (f : Arc A a b) (g : Arc B c d) (disj : Disjoint A B)
    (ac : a.re < c.re) (cd : c.re < d.re) (db : d.re < b.re)
    (l : Mark A c s) (r : Mark A d t) : s = t :=
  consistent f g disj cd ac.le db.le le_rfl le_rfl
    (l.above g.first disj) (r.above g.last disj)

theorem interleaved (f : Arc A a b) (g : Arc B c d) (disj : Disjoint A B)
    (ac : a.re < c.re) (cb : c.re < b.re) (bd : b.re < d.re)
    (l : Mark A c s) (r : Mark B b t) : s ≠ t := by
  have e : Above A B b.re (!t) := by
    have q := r.above f.last disj.symm
    cases t <;> exact q
  rw [consistent f g disj cb ac.le le_rfl le_rfl bd.le (l.above g.first disj) e]
  cases t <;> decide

end
end Voronoi.LinearSlice
