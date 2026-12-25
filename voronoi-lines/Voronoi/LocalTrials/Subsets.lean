import Voronoi.LocalTrials.Meet

/-!
# Every third round has a common order on any patch
-/

namespace Voronoi.LocalTrials

open Finset Endpoint Timeline LocalForks
open scoped Classical
noncomputable section

variable {ι α β γ δ : Type} {E V : Finset (δ × δ)} {A B C D : δ × δ}
variable {h n m r L : ℕ} {u : ι → ℕ} {o : Suffix.Role} {f : Suffix.Board ι α β γ}
variable {name : δ × δ → β} {v : δ → α} {q : δ → ι} {x : Fin h → δ × δ → ι}

def pick (l : 3*n ≤ h) (i : Fin n) : Fin h := ⟨3*i.val,by omega⟩

theorem on_patch (a : SuffixRows.Trial f u o E h L name v q x)
    (l : 3*n ≤ h) (y : V ⊆ E) (p : Patch V) :
    f.Trial u o V n L name v q (x ∘ pick l) := by
  refine ⟨fun _ _ h => a.labels _ _ (y h),
    fun _ _ _ => (card_le_card (filter_subset_filter _ y)).trans (a.copies ..),
    fun _ _ h => a.used _ _ (y h),?_,
    fun _ _ h => a.linked _ _ (y h),
    fun _ _ _ r _ t => a.cell _ _ _ (y r) _ (y t)⟩
  intro i j lt A g B b
  obtain ⟨C,c,D,d,⟨e,z⟩,⟨e',z'⟩,⟨e'',z''⟩⟩ := three p g b
  let k : Fin h := ⟨3*i.val+1,by omega⟩
  let r : Fin h := ⟨3*i.val+2,by omega⟩
  have x₁ : pick l i < k := Nat.lt_succ_self _
  have x₂ : k < r := Nat.lt_succ_self _
  have x₃ : r < pick l j := by simp only [Fin.lt_def,r,pick] at *; omega
  exact (a.later _ _ x₁ _ (y g) _ (y c) e z).trans
    ((a.later _ _ x₂ _ (y c) _ (y d) e' z').trans
      (a.later _ _ x₃ _ (y d) _ (y b) e'' z''))

end
end Voronoi.LocalTrials
