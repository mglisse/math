import Voronoi.SlideRows.Moves

/-!
# Observation of the same coarse cell controls relative motion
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

variable (all : ∀ i ∈ I, Sentry.Seen s i)
variable (g : RunLists.Observed I (w ∘ s.fine) (f.R.long e)
    (fun i j => s.coarse i = s.coarse j) X V l E)
include all g

theorem paired (m : z ∈ E) (i j) : Beam.Pair f e (X i z) (X j z) :=
  Sentry.pair (all _ (g.mem i z m)) (all _ (g.mem j z m))
    ((g.label i z m).trans (g.label j z m).symm) (g.same i j z m)

theorem hit (m : z ∈ E) (i) : S.Hit (X i z) (l z).1 (l z).2 := by
  rw [← g.label i z m]
  exact f.roles.long (paired all g m i i).mem e

theorem seen (u₀ : Z → Fin n) (u₁ : Fin b → Z → Fin n) :
    Seen (⟨l,fun z => X (u₀ z) z,fun i z => X (u₁ i z) z⟩ : Table S Z b) V E 1 :=
  ⟨g.copies,fun z m => hit all g m (u₀ z),fun z m i => hit all g m (u₁ i z)⟩

theorem columns (ord : Branches.Traversal w) (sm : ∀ z i, (s.fine (X (u₀ z) z)).radius ≤ (s.fine (X i z)).radius) :
    RankRows.Columns (fun i z => s.fine (X i z)) V E w (fun z => f.pos (X (u₀ z) z)) (10^23) :=
  RankRows.columns ord g (fun i z m => near s (paired all g m _ _) (sm z i))

end
end Voronoi.SlideRows
