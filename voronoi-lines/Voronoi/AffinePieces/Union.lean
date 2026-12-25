import Voronoi.AffinePieces.Exceptions

/-!
# Uniting the exceptional layers
-/

namespace Voronoi.AffinePieces

open Finset Slopes
open scoped Classical
noncomputable section

variable {α β γ ι δ : Type} {k n m l b h : ℕ} {W : Finset α}
variable {t : ι → α → ℝ} {f g : ι → α → ℕ}

theorem many (S : Finset γ) (Q : γ → ι → Prop) (q : ∀ y ∈ S, ExceptFor k (Q y)) :
    ExceptFor (S.card*k) (fun i => ∀ y ∈ S, Q y i) := by
  unfold ExceptFor at q
  choose! B h v using q
  refine ⟨S.biUnion B,Exponent.Storage.union_card_le S B h,?_⟩
  intro i m y a
  exact v y a i (fun t => m (mem_biUnion.mpr ⟨y,a,t⟩))

theorem all [Fintype γ] (Q : γ → ι → Prop) (q : ∀ y, ExceptFor k (Q y)) :
    ExceptFor (Fintype.card γ*k) (fun i => ∀ y, Q y i) := by
  rw [← card_univ]
  exact (many univ Q (fun y _ => q y)).map fun _ d y => d y (mem_univ _)

end
end Voronoi.AffinePieces
