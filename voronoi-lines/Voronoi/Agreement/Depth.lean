import Voronoi.Agreement.Bounds
import Voronoi.Endpoint.Words

/-!
# A common word of cuts with a split in each part
-/

namespace Voronoi.Agreement

open Finset Repetition Synchrony
open scoped Classical
noncomputable section

variable {a b c d i j k l m n p q r s t h M : ℕ} {A B : Finset ℕ}

open Endpoint.Cuts (Block Ordered)

theorem depth (f : ℕ → Block) (v : Ordered f (need r k))
    (p : ∀ i < need r k, (f i).lo ∈ A ∧ (f i).hi ∈ B ∧ (f i).hi ≤ M) :
    ∃ w ∈ words r M k A, w ∈ words r M k B ∧ ∃ x : Fin k → ℕ,
      (∀ i, x i < need r k ∧ (f (x i)).hit ≤ w i) ∧
      ∀ i j, i < j → w i < (f (x j)).hit := by
  obtain ⟨w,a,b,u⟩ := block r k (fun i => (f i).lo) (fun i => (f i).hi) v
    (fun i m => ⟨(p i m).1,(p i m).2.1,(f i).le,(p i m).2.2⟩)
  have f0 (j : Fin k) := (Nat.le_add_right _ _).trans_lt (last r j)
  exact ⟨w,a,b,start r,fun i => ⟨f0 i,(f _).upper.trans (u i).1.le⟩,
    fun i j l => (u i).2.trans_lt ((v _ _ (following r l) (f0 j)).trans_le (f _).lower)⟩

end
end Voronoi.Agreement
