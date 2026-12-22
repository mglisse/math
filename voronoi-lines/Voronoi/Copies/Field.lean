import Voronoi.Exponent.Dyadic

/-!
# Remembering one scale at a vertex of a mark
-/

namespace Voronoi.Copies

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} [Fintype α] [LinearOrder α] [Fintype β]
variable {F G : α → α → Prop} {M N : Finset (Finset α)} {p : β → α} {v : α → α → β}
variable {a b k n q m D L : ℕ}

variable {B : ℝ} {a₀ : α → α → ℝ} {i j : Finset α} {x y z : α} {J : ℕ}
omit [Fintype α] [LinearOrder α]

/-- At the vertex x of this mark all pair values are positive
and fit one fixed-ratio interval. -/
def Fits (B : ℝ) (a₀ : α → α → ℝ) (i : Finset α) (x : α) :=
  ∃ r : ℝ, 0 < r ∧ ∀ y ∈ i, x ≠ y → a₀ x y ∈ Set.Icc r (B*r)

def value (B : ℝ) (a₀ : α → α → ℝ) (i : Finset α) (x : α) :=
  if h : Fits B a₀ i x then some (Classical.choose h) else none

def field (B : ℝ) (a₀ : α → α → ℝ) (i : Finset α) (x : α) :=
  (value B a₀ i x).map Nearest.Dyadic.idx

def shade (B : ℝ) (J : ℕ) (a₀ : α → α → ℝ) (i : Finset α) (x : α) :=
  (value B a₀ i x).map (Nearest.Dyadic.color J)

theorem measured {r} (s : value B a₀ i x = some r) :
    0 < r ∧ ∀ y ∈ i, x ≠ y → a₀ x y ∈ Set.Icc r (B*r) := by
  unfold value at s
  split at s
  · rename_i h
    cases s
    exact Classical.choose_spec h
  contradiction

theorem same_field (b : B ≤ 2^J) (u : y ∈ i) (w : y ∈ j) (d : x ≠ y)
    (c : shade B J a₀ i x = shade B J a₀ j x) :
    field B a₀ i x = field B a₀ j x := by
  unfold field
  unfold shade at c
  cases s : value B a₀ i x <;> cases t : value B a₀ j x <;>
    simp only [s,t,Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at c ⊢
  obtain ⟨p,h⟩ := measured s
  obtain ⟨q,g⟩ := measured t
  exact le_antisymm (not_lt.mp fun l => (Nearest.Dyadic.gap b q p c.symm l).not_ge
    ((h y u d).1.trans (g y w d).2)) (not_lt.mp fun l => (Nearest.Dyadic.gap b p q c l).not_ge
    ((g y w d).1.trans (h y u d).2))

theorem comparable (pos : 0 < B) (ok : Fits B a₀ i x)
    (u : y ∈ i) (d : x ≠ y) (w : z ∈ j) (l : x ≠ z)
    (c : field B a₀ i x = field B a₀ j x) : a₀ x y ≤ 2*B*a₀ x z := by
  have s : value B a₀ i x = some (Classical.choose ok) := dif_pos ok
  unfold field at c
  rw [s] at c
  cases t : value B a₀ j x with
  | none => rw [t] at c; contradiction
  | some r =>
    rw [t,Option.map_some,Option.map_some,Option.some.injEq] at c
    obtain ⟨p,h⟩ := measured s
    obtain ⟨q,g⟩ := measured t
    have m := (Nearest.Dyadic.band p c).2.trans (mul_le_mul_of_nonneg_left
      ((Nearest.Dyadic.lower q).trans (g z w l).1) (by norm_num))
    exact (h y u d).2.trans ((mul_le_mul_of_nonneg_left m pos.le).trans_eq (by ring))

end
end Voronoi.Copies
