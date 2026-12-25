import Voronoi.Brace.Two

/-!
# One observation per pair of steps suffices also for short rows
-/

namespace Voronoi.Brace

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d θ τ ε δ σ A B C D T K R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
open Dial Batch Pointer Scalar
variable {b c : Frame R3} {zone : Zone} {h L₀ K₀ : ℕ}
open Departure Pitch Iris
variable {rep : Finset S.label → Finset S.label} {U₀ : Finset S.label → g.Cell}
variable {Q₁ : Finset S.label → R3} {a : Bool → Finset S.label → Tag g}

/-- The cut event k on this same edge replaces the local center in the
decision. The safety margin pays for their small angular difference. -/
def takeRight (f : Model S p) (j k : Finset S.label) :=
  theta f j ≤ 10^20 * delta f false j k

theorem draw (d : Merger.Rows s I g U₀ rep) (h : Batch.Data f I .stable n)
    (w : Pupil.Chosen f I) (g₀ : Tools p) (mi : i ∈ I) (mj : j ∈ I)
    (p : f.R.short i = f.R.short j) (z : rep i = rep j)
    (v : time I f i < time I f j) (q : theta f j ≤ theta f i)
    (x : ang f c i ≤ 10^42*theta f i) (y : ang f c j ≤ 10^42*theta f j)
    (tiny : 10^23*ang f c k ≤ theta f j) :
    (takeRight f j k → Draw s rep c i j j) ∧ (¬takeRight f j k → Draw s rep c i j i) := by
  constructor
  · intro l
    unfold takeRight at l
    have u : theta f j ≤ 10^21*ang f c j := by
      linarith only [l,tiny,tp f (h.mem mj),Tripod.triangle f false c j k]
    exact ⟨.inr rfl,u,valid d h mj y (own d g₀ mj u)⟩
  intro l
  rcases le_total (theta f i) (10^21*ang f c i) with t|t
  · exact ⟨.inl rfl,q.trans t,valid d h mi x (own d g₀ mi t)⟩
  unfold takeRight at l
  have u : 2*10^19*ang f c j ≤ theta f j := by
    linarith only [l,tiny,tp f (h.mem mj),Tripod.triangle' f false c j k]
  obtain ⟨o,r⟩ := two h w mi mj p v q t u
  refine ⟨.inl rfl,o,valid d h mi x ?_⟩
  rw [z]
  exact (own d g₀ mj o).more (mul_le_mul_of_nonneg_right r (norm_nonneg _))

end
end Voronoi.Brace
