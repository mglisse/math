import Voronoi.AffinePieces.Sum

/-!
# Truncated subtraction adds just one candidate
-/

namespace Voronoi.AffinePieces

open Finset Slopes
open scoped Classical
noncomputable section

variable {α β γ ι δ : Type} {k n m l b h : ℕ} {W : Finset α}
variable {t : ι → α → ℝ} {f g : ι → α → ℕ}

variable [Fintype ι] [LinearOrder ι]

theorem Pieces.sub (p : Pieces t W n b f) (q : Pieces t W m h g) (s : Ordered W t) :
    Pieces t W (n*m+1) (b+h+(b+h+n*m)) (fun i x => f i x - g i x) := by
  obtain ⟨L,u,w⟩ := p.pair q
  refine ⟨insert (0,0) (L.image (fun z => z.1 - z.2)),
    (card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans u) _),
    (w.and (p.lt q s)).map ?_⟩
  rintro i ⟨⟨z,j,a,d⟩,r⟩
  by_cases less : ∃ x ∈ W, f i x < g i x
  · obtain ⟨x,l,v⟩ := less
    refine ⟨_,mem_insert_self ..,?_⟩
    intro y m
    have e : f i y < g i y :=
      of_decide_eq_true ((r x l y m).symm.trans (decide_eq_true v))
    simp [value,Nat.sub_eq_zero_of_le e.le]
  refine ⟨_,mem_insert_of_mem (mem_image_of_mem _ j),?_⟩
  intro x l
  have v : g i x ≤ f i x := le_of_not_gt (fun b => less ⟨x,l,b⟩)
  rw [difference,a x l,d x l,Nat.cast_sub v]

end
end Voronoi.AffinePieces
