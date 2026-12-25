import Voronoi.Exponent.Blocks

/-!
# A list in strictly increasing order of offsets
-/

namespace Voronoi.RowMarks

open Finset
open scoped Classical
noncomputable section

variable {α β : Type} {S T E U W : Finset α} {l r : ℝ} {e f k : α} {p : α → ℝ}
variable {n m i j : ℕ} {a : ℕ → α}

structure Lineup (p : α → ℝ) (U : Finset α) (a : ℕ → α) : Prop where
  mem : ∀ i < U.card, a i ∈ U
  inc : ∀ ⦃i j⦄, i < j → j < U.card → p (a i) < p (a j)

theorem lineup (s : U.Nonempty) (inj : Set.InjOn p U) : ∃ a, Lineup p U a := by
  let V := U.image p
  have v : V.card = U.card := card_image_of_injOn inj
  let g := V.orderIsoOfFin v
  have h (i : Fin U.card) : ∃ x ∈ U, p x = g i :=
    mem_image.mp (g i).2
  choose t m k using h
  obtain ⟨x,_⟩ := s
  let a (i : ℕ) := if u : i < U.card then t ⟨i,u⟩ else x
  refine ⟨a,fun i u => ?_,fun i j l u => ?_⟩
  · rw [show a i = t ⟨i,u⟩ from dif_pos u]
    exact m _
  have o := l.trans u
  rw [show a i = t ⟨i,o⟩ from dif_pos o, show a j = t ⟨j,u⟩ from dif_pos u,k,k]
  exact g.strictMono (show (⟨i,o⟩ : Fin U.card) < ⟨j,u⟩ from l)

def amount (n : ℕ) := (n-3)/2

def slot (i : ℕ) := 2*i+2

theorem reach (h : i < amount n) : slot i + 1 < n - 1 := by
  unfold amount slot at *
  omega

theorem enough (n : ℕ) : n ≤ 4 + 2 * amount n := by
  unfold amount
  omega

theorem separate (h : i < j) : slot i + 1 < slot j := by
  unfold slot
  omega

end
end Voronoi.RowMarks
