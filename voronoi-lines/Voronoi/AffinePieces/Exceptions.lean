import Voronoi.Slopes.Change

/-!
# Properties holding outside a bounded number of layers
-/

namespace Voronoi.AffinePieces

open Finset Slopes
open scoped Classical
noncomputable section

variable {α β γ ι δ : Type} {k n m l b h : ℕ} {W : Finset α}
variable {t : ι → α → ℝ} {f g : ι → α → ℕ}

def ExceptFor (k : ℕ) (Q : ι → Prop) :=
  ∃ B : Finset ι, B.card ≤ k ∧ ∀ i, i ∉ B → Q i

variable {P Q : ι → Prop}

theorem always (t : ∀ i, P i) : ExceptFor 0 P :=
  ⟨∅,by simp,fun i _ => t i⟩

theorem ExceptFor.map (p : ExceptFor k P) (u : ∀ i, P i → Q i) : ExceptFor k Q := by
  obtain ⟨B,h,v⟩ := p
  exact ⟨B,h,fun i m => u i (v i m)⟩

theorem ExceptFor.mono (p : ExceptFor k P) (u : k ≤ n) : ExceptFor n P := by
  obtain ⟨B,h,v⟩ := p
  exact ⟨B,h.trans u,v⟩

theorem ExceptFor.and (p : ExceptFor k P) (q : ExceptFor n Q) :
    ExceptFor (k+n) (fun i => P i ∧ Q i) := by
  obtain ⟨B,h,v⟩ := p
  obtain ⟨C,j,w⟩ := q
  exact ⟨B ∪ C,(card_union_le ..).trans (Nat.add_le_add h j),fun i m =>
    ⟨v i (fun x => m (mem_union_left _ x)),w i (fun x => m (mem_union_right _ x))⟩⟩

theorem ExceptFor.one [Fintype ι] (p : ExceptFor k P) (a : k < Fintype.card ι) :
    ∃ i, P i := by
  obtain ⟨B,h,v⟩ := p
  by_contra! d
  have b : univ ⊆ B := fun i _ => of_not_not fun z => d i (v i z)
  exact a.not_ge ((card_univ.symm.le.trans (card_le_card b)).trans h)

end
end Voronoi.AffinePieces
