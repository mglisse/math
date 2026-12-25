import Voronoi.MixedLists.Agree

/-!
# An end in every test on the underlying lines
-/

namespace Voronoi.MixedLists

open Finset Exponent Exponent.Count Exponent.Nearest MixedBlocks
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K D A c M H R C B η δ ξ : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {U N O P Q : R3} {σ : Bool → Bool}
variable {I I' : Finset S.label} {l l' : S.label}
variable {G : TestGraph S 0} {r s : Fin (S.k+2)}

open CoreTable GraphCopies LocalLists PlaneCopies Compression
variable {T : Table S Z n}

theorem ends (test : Test d C c η δ ξ B b) (p : Seen T V F L) (u : Lines T F ξ)
    (w : Agree T F C c η δ ξ B b) (h : Small V F) (ne : r ≠ s) (colors : Colors T F r s) :
    SixEdges.Ends (OpposedRows.Pairs T F) := by
  obtain ⟨G,z,y,all⟩ := OpposedRows.representatives ne colors h
  obtain ⟨O,N,U,t,unit,look,gap⟩ := w
  have a : SixEdges.Blocks G := by
    refine series (S:=S.inUnits O one_pos) (G:=shift G O) test unit
      (X:=fun i e => T.X (t i) (z e)) (U:=U) ?_ ?_ ?_ ?_ ?_
    · intro i e
      have j := y.hit p (t i) e
      exact ⟨j.mem,j.left,j.right,j.ne⟩
    · intro i e
      change Look (S.inUnits O one_pos) (T.X (t i) (z e)) (G.x e) (G.y e) N U C c η δ ξ
      rw [← y.first,← y.last]
      exact look _ (y.mem e) i
    · intro e f
      change ‖(S.L (G.x e)).u-(S.L (G.x f)).u‖ ≤ ξ/2
      rw [← y.first,← y.first]
      exact u false _ (y.mem e) _ (y.mem f)
    · intro e f
      change ‖(S.L (G.y e)).u-(S.L (G.y f)).u‖ ≤ ξ/2
      rw [← y.last,← y.last]
      exact u true _ (y.mem e) _ (y.mem f)
    exact fun _ _ lt e f => gap lt _ (y.mem e) _ (y.mem f)
  intro l W v
  refine a.ends l W ?_
  intro x m
  obtain ⟨a,f,r,n⟩ := v x m
  exact ⟨all x l a,f,all x f r,n⟩

end
end Voronoi.MixedLists
