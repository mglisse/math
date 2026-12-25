import Voronoi.RampRows.Table

/-!
# Restoring the upper scale between incident columns
-/

namespace Voronoi.RampRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths SpatialTree Tier Plot Tickets CoreTable PlaneCopies Compression NodeRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q j F N : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a a' : ℕ → ℕ} {e : Bool} {i i' : Finset S.label}
variable {p : Plot.Parameters (some d)} {f : Plot.Model S p} {s : Plot.Scene f}
variable {w w' : s.Cell → ℕ} {u v r : Finset S.label → s.Cell} {D₁ : Finset S.label → ℝ}
variable {Z β : Type} {E W : Finset Z} {x y z : Z} {a₀ : Bool}
variable {V : Bool → Z → β} {l : Z → S.label × S.label}
variable {X : Fin n → Z → Finset S.label} {B : BranchRows.Selection n b k}
variable {i₀ i₁ i₂ : Fin n} {j₀ j₁ : Fin b}

theorem bound (g : BranchRows.Rows S.M s.coarse s.leaf (f.R.long e)
    (PairLists.Below s.coarse s.leaf) X V l E)
    (B : BranchRows.Selection n b k) (pos : 2 ≤ K) (high : 4*K ≤ 16^k) :
    TopRows.Bound (table S X l B) V E 1 (Tilted.start f.t) (Tilted.scale S)
      (center f X B) (radius S X B) 1 K := by
  refine ⟨nodes g B pos high,fun _ m => base g B m true,?_⟩
  intro a x u y v eq i j lt
  rw [one_mul]
  exact transfer (X:=X) (i₀:=B.rows i) (i₁:=B.rows j) g u v eq pos high (B.gap lt)

theorem repeated (ord : Branches.Traversal w) (pos : 2 ≤ K) (high : 4*K ≤ 16^k)
    (test : TopRows.Test S (Tilted.start f.t) (Tilted.scale S) 1 K h 1 b J) (e : Bool) :
    PairLists.Repeated S.M s.coarse s.leaf (f.R.long e) w h (BranchRows.span (b+1) k) J := by
  intro Z β _ V l E X size obs
  obtain ⟨B⟩ := BranchRows.sample (k:=k) (Nat.succ_pos b)
  have g := BranchRows.reverse (r:=s.leaf) ord obs obs.same
  exact test size (TopRows.restrict (bound g B pos high) (Subset.refl E)
    (Fin.castLEOrderEmb (Nat.le_succ b)))

end
end Voronoi.RampRows
