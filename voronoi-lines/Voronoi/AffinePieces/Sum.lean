import Voronoi.AffinePieces.Order

/-!
# Sums and scalar multiples
-/

namespace Voronoi.AffinePieces

open Finset Slopes
open scoped Classical
noncomputable section

variable {α β γ ι δ : Type} {k n m l b h : ℕ} {W : Finset α}
variable {t : ι → α → ℝ} {f g : ι → α → ℕ}

theorem Pieces.add (p : Pieces t W n b f) (q : Pieces t W m h g) :
    Pieces t W (n*m) (b+h) (fun i x => f i x + g i x) := by
  obtain ⟨L,u,w⟩ := p.pair q
  refine ⟨L.image (fun z => z.1 + z.2),card_image_le.trans u,w.map ?_⟩
  rintro i ⟨z,j,a,d⟩
  refine ⟨_,mem_image_of_mem _ j,?_⟩
  intro x l
  rw [Nat.cast_add,← a x l,← d x l]
  simp only [value,Prod.fst_add,Prod.snd_add]
  ring

theorem Pieces.times (p : Pieces t W n b f) (k : ℕ) :
    Pieces t W n b (fun i x => k*f i x) := by
  obtain ⟨L,u,w⟩ := p
  refine ⟨L.image (fun z => (k*z.1,k*z.2)),card_image_le.trans u,w.map ?_⟩
  rintro i ⟨z,j,a⟩
  refine ⟨_,mem_image_of_mem _ j,?_⟩
  intro x l
  rw [Nat.cast_mul,← a x l]
  simp only [value]
  ring

end
end Voronoi.AffinePieces
