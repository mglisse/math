import Voronoi.HighLists.Series
import Voronoi.OpposedRows.Comparison

/-!
# Projecting a common vertical test onto the pairs of labels
-/

namespace Voronoi.HighLists

open Finset Exponent Exponent.Count Exponent.Nearest HighBlocks
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {K B γ ξ : ℝ} {i j : Fin n} {r s : Fin (S.k+2)} {N O P Q : R3}
variable {G : TestGraph S 0} {I : Finset S.label} {l l' : S.label}

open CoreTable GraphCopies LocalLists PlaneCopies Compression
variable {T : Table S Z n}

/-- For each small test, choose a pole and a subsequence in any order. -/
def Agree (T : Table S Z n) (F : Finset Z) (K γ ξ B : ℝ) (b : ℕ) :=
  ∃ (N O P Q : R3) (t : Fin b → Fin n), ‖N‖ = 1 ∧ 2*γ ≤ ‖P-Q‖ ∧
    (∀ e ∈ F, ∀ i, Look S (T.X (t i) e) (T.l e).1 (T.l e).2 N O P Q K ξ) ∧
    ∀ ⦃i j⦄, i < j → ∀ e ∈ F, ∀ f ∈ F, B*S.Z N (T.X (t i) e) < S.Z N (T.X (t j) f)

theorem ends (test : Test d K γ ξ B b) (big : 1 ≤ K) (p : Seen T V F L)
    (w : Agree T F K γ ξ B b) (h : Small V F) (ne : r ≠ s) (colors : Colors T F r s) :
    SixEdges.Ends (OpposedRows.Pairs T F) := by
  obtain ⟨G,z,c,all⟩ := OpposedRows.representatives ne colors h
  obtain ⟨N,O,P,Q,t,unit,far,look,gap⟩ := w
  have a : SixEdges.Blocks G := by
    refine series test big unit far (X:=fun i e => T.X (t i) (z e)) (O:=O)
      (fun i => c.hit p (t i)) ?_ ?_
    · intro i e
      rw [← c.first,← c.last]
      exact look _ (c.mem e) i
    exact fun _ _ lt e f => gap lt _ (c.mem e) _ (c.mem f)
  intro y U v
  refine a.ends y U ?_
  intro x m
  obtain ⟨l,f,r,n⟩ := v x m
  exact ⟨all x y l,f,all x f r,n⟩

end
end Voronoi.HighLists
