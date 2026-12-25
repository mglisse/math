import Voronoi.SlideRows.Gather

/-!
# The local repeated-name test at fine cells
-/

namespace Voronoi.SlideRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths SpatialTree Tier Plot Tickets CoreTable PlaneCopies Compression
open scoped Classical
noncomputable section

variable {d n m b h L J k q j F N : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a a' : ℕ → ℕ} {e : Bool} {i i' : Finset S.label}
variable {p : Plot.Parameters (some d)} {f : Plot.Model S p} {s : Plot.Scene f}
variable {w w' : s.Cell → ℕ} {u v r : Finset S.label → s.Cell} {D₁ : Finset S.label → ℝ}
variable {Z β : Type} {E W : Finset Z} {x y z : Z} {a₀ : Bool}
variable {V : Bool → Z → β} {l : Z → S.label × S.label}
variable {X : Fin n → Z → Finset S.label}
variable {i₀ i₁ i₂ : Fin n} {j₀ j₁ : Fin b}
variable {I : Finset (Finset S.label)} {D : ℕ} {u₀ : Z → Fin n} {u₁ : Fin b → Z → Fin n}
variable {Y : Z → R3} {T : Table S Z b} {r₁ : Fin b → Z → ℝ}

def slots (D b : ℕ) := Strips.steps D b+1

theorem many (D b : ℕ) : 2 ≤ slots D b :=
  Nat.succ_le_succ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))

theorem graph (ord : Branches.Traversal w) (all : ∀ i ∈ I, Sentry.Seen s i)
    (cfg : Setup G ε) (pack : RankRows.Setup R3 D (10^23) (RankRows.gapSize (10^23) G))
    (test : RadialMoves.Test d 1 h b J ε) (e : Bool) :
    RunLists.Test I (w ∘ s.fine) (f.R.long e) (fun i j => s.coarse i = s.coarse j)
      h (slots D b) J := by
  intro Z β _ V l E X size obs
  obtain ⟨T,Y,v⟩ := gather all obs ord cfg pack (Nat.le_succ (Strips.steps D b))
  exact test size v le_rfl

def Paid (d h N : ℕ) :=
  ∃ b J, RunLists.Cost 0 h b J N ∧
    ∀ {S : Sample R3 (some d)} {p : Plot.Parameters (some d)} {f : Model S p}
      {s : Scene f} {w : s.Cell → ℕ} {I : Finset (Finset S.label)},
      Branches.Traversal w → (∀ i ∈ I, Sentry.Seen s i) → ∀ e,
        RunLists.Test I (w ∘ s.fine) (f.R.long e)
          (fun i j => s.coarse i = s.coarse j) h b J

end
end Voronoi.SlideRows
