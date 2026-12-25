import Voronoi.BranchRows.Scale
import Voronoi.ShortCore.Sampling

/-!
# Sampling with room for a central observation and transfers
-/

namespace Voronoi.BranchRows

open Finset Branches SpatialTree RunLists
open scoped Classical
noncomputable section

variable {ι α β Z : Type} {I : Finset ι} {E W : Finset Z} {z u v : Z}
variable {n b m k h : ℕ} {a : Bool} {V : Bool → Z → β} {l : Z → α × α}
variable {U : Type} [MetricSpace U] {S : Finset U} {f : Levels S}
variable {q r : ι → Node f} {w : Node f → ℕ} {e : ι → α × α}
variable {R : ι → ι → Prop} {X : Fin n → Z → ι} {i j t : Fin n}

structure Selection (n b k : ℕ) where
  core : Fin n
  many : 1 < core.val
  rows : Fin b ↪o Fin n
  first : ∀ i, core.val+k+3 < (rows i).val
  gap : ∀ ⦃i j⦄, i < j → (rows i).val+k+3 < (rows j).val

def span (b k : ℕ) := ShortCore.span b (k+5)

theorem big (p : 0 < b) : 2 ≤ span b k := by
  unfold span ShortCore.span
  exact Nat.succ_le_succ (Nat.mul_pos p (by omega))

theorem sample (p : 0 < b) : Nonempty (Selection (span b k) b k) := by
  obtain ⟨t,z,g⟩ := ShortCore.sample (b:=b) (k:=k+5)
  have size : k+5 < span b k := (z ⟨0,p⟩).trans (t ⟨0,p⟩).isLt
  refine ⟨⟨⟨2,by omega⟩,by change (1:ℕ)<2; decide,t,?_,?_⟩⟩
  · intro i
    change 2+k+3 < (t i).val
    have := z i
    omega
  intro i j lt
  have := g lt
  omega

end
end Voronoi.BranchRows
