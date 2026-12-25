import Voronoi.HingeRows.Neighbors

/-!
# One extra intermediate round joins the two paths
-/

namespace Voronoi.HingeRows

open Finset Endpoint Timeline LocalForks
open scoped Classical
noncomputable section

variable {ι α β γ δ : Type} {E V : Finset (δ × δ)} {A B C D : δ × δ}
variable {h n m r L : ℕ} {u : ι → ℕ} {o : Suffix.Role} {f : Suffix.Board ι α β γ}
variable {name : δ × δ → β} {v : δ → α} {q : δ → ι} {x : Fin h → δ × δ → ι}


theorem trial (a : SuffixRows.Trial f u o E h L name v q x)
    (l : 3*(2*n) ≤ h) (A : δ × δ) :
    f.Trial u o (around E A) n L name v q (x ∘ rounds l) := by
  have y := sub E A
  refine ⟨fun _ _ h => a.labels _ _ (y h),
    fun _ _ _ => (card_le_card (filter_subset_filter _ y)).trans (a.copies ..),
    fun _ _ h => a.used _ _ (y h),?_,
    fun _ _ h => a.linked _ _ (y h),
    fun _ _ _ r _ t => a.cell _ _ _ (y r) _ (y t)⟩
  intro i j lt B g C b
  obtain ⟨_,V,g,p,a₁,b₁⟩ := mem_filter.mp g
  obtain ⟨_,W,t,w,a₂,c₂⟩ := mem_filter.mp b
  let k : Fin (2*n) := ⟨2*i.val+1,by omega⟩
  have x₁ : takeEven i < k := Nat.lt_succ_self _
  have x₂ : k < takeEven j := by simp only [Fin.lt_def,k,takeEven] at *; omega
  exact ((LocalTrials.on_patch a l g p).later _ _ x₁ _ b₁ _ a₁).trans
    ((LocalTrials.on_patch a l t w).later _ _ x₂ _ a₂ _ c₂)

end
end Voronoi.HingeRows
