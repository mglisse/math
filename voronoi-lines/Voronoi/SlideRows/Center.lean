import Voronoi.SlideRows.Pair

/-!
# Distances from the chosen center in every column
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

theorem center (p : Setup G ε)
    (gap : ∀ z ∈ E, ∀ i, G*(s.fine (X (u₀ z) z)).radius ≤ (s.fine (X (u₁ i z) z)).radius)
    (m : z ∈ E) (i : Fin b) (a : Bool) :
    let T := (⟨l,fun z => X (u₀ z) z,fun i z => X (u₁ i z) z⟩ : Table S Z b)
    let O := f.pos (X (u₀ z) z)
    (s.fine (X (u₁ i z) z)).radius ≤ dist (contact T i z a) O ∧
      dist (contact T i z a) O ≤ 10^23*(s.fine (X (u₁ i z) z)).radius := by
  dsimp only
  have t := (mul_le_mul_of_nonneg_right p.big (s.fine _).pos.le).trans (gap z m i)
  apply compare s (paired all g m (u₀ z) (u₁ i z)) t
  change Endpoint.side a (l z) = _ ∨ Endpoint.side a (l z) = _
  rw [← g.label (u₀ z) z m]
  cases a
  · exact .inl rfl
  exact .inr rfl

end
end Voronoi.SlideRows
