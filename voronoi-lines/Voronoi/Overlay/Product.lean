import Voronoi.Overlay.High

/-!
# Composing tests on a separated product
-/

namespace Voronoi.Overlay

open Finset Exponent Exponent.Count Timeline
open scoped Classical
noncomputable section

variable {α β E F : Type} [Fintype α] [LinearOrder α]
variable {M N : Finset (Finset α)} {H : Finset (α × α)}
variable {i j : Finset α} {e : α × α} {m n b c d L C q : ℕ} {K R J a : ℝ}
variable {u : Finset α → E} {v : Finset α → F}

variable [MetricSpace E] [MetricSpace F]

theorem Test.product (p : Test M u c K C) (k : 2 ≤ K)
    (q : ∀ i ∈ M, Test (fiber M u i) v b K L)
    (sep : ∀ i j, u i ≠ u j → R ≤ dist (u i) (u j)) (cap : ∀ i j, dist (v i) (v j) < R) :
    Test M (fun j => (u j,v j)) (b+1+c) K (max C L) := by
  intro i m A H w
  rcases split A k R with ⟨f,low,hi⟩|⟨f,hi⟩
  · have a := (q i m).raise (le_max_right C L)
    exact a i (mem_filter.mpr ⟨m,rfl⟩) (A.select f) H
      fun e z => smaller (e:=e) sep low hi (select (e:=e) (w e z) f)
  exact (p.raise (le_max_left C L)) i m (A.select f) H
    fun e z => larger (e:=e) cap hi (select (e:=e) (w e z) f)

end
end Voronoi.Overlay
