import Voronoi.RowMarks.Gaps

/-!
# Leaving the first and last marks outside the graph
-/

namespace Voronoi.RowMarks

open Finset
open scoped Classical
noncomputable section

variable {α β : Type} {S T E U W : Finset α} {l r : ℝ} {e f k : α} {p : α → ℝ}
variable {n m i j : ℕ} {a : ℕ → α}

def alternate (a : ℕ → α) (n : ℕ) := (range (amount n)).image (fun i => a (slot i))

theorem mem_alt : e ∈ alternate a n ↔ ∃ i < amount n, a (slot i) = e := by
  simp [alternate]

namespace Lineup
variable (u : Lineup p U a)
include u

theorem sub : alternate a U.card ⊆ U := by
  intro e m
  obtain ⟨i,k,rfl⟩ := mem_alt.mp m
  have t := reach k
  exact u.mem _ (by omega)

theorem earlier (g : i < j) (h : j < amount U.card) :
    p (a (slot i)) < p (a (slot j)) := by
  have l := separate g
  have t := reach h
  exact u.inc (by omega) (by omega)

theorem number : (alternate a U.card).card = amount U.card := by
  unfold alternate
  rw [card_image_of_injOn,card_range]
  intro i hi j hj eq
  change a (slot i) = a (slot j) at eq
  have e := congrArg p eq
  rcases lt_trichotomy i j with l|t|r
  · exact ((u.earlier l (mem_range.mp hj)).ne e).elim
  · exact t
  exact ((u.earlier r (mem_range.mp hi)).ne e.symm).elim

theorem later (h : i < amount U.card) (m : k ∈ alternate a U.card)
    (g : p (a (slot i)) < p k) : p (a (slot i+1)) < p k := by
  obtain ⟨j,l,rfl⟩ := mem_alt.mp m
  have t := reach l
  rcases lt_trichotomy i j with a|rfl|b
  · exact u.inc (separate a) (by omega)
  · exact (lt_irrefl _ g).elim
  exact (g.not_ge (u.earlier b h).le).elim

end Lineup

end
end Voronoi.RowMarks
