import Voronoi.AffinePieces.Truncate

/-!
# Complementing a bounded family about a fixed cap
-/

namespace Voronoi.AffinePieces

open Finset Slopes
open scoped Classical
noncomputable section

variable {α β γ ι δ : Type} {k n m l b h : ℕ} {W : Finset α}
variable {t : ι → α → ℝ} {f g : ι → α → ℕ}

theorem Pieces.reverse (p : Pieces t W n b f) {M : ℕ}
    (cap : ∀ i x, x ∈ W → f i x ≤ M) :
    Pieces t W n b (fun i x => M - f i x) := by
  obtain ⟨L,u,w⟩ := p
  refine ⟨L.image (fun z => ((0,M) : Form) - z),card_image_le.trans u,w.map ?_⟩
  rintro i ⟨z,j,a⟩
  refine ⟨_,mem_image_of_mem _ j,?_⟩
  intro x l
  rw [difference,a x l,Nat.cast_sub (cap i x l)]
  simp [value]

end
end Voronoi.AffinePieces
