import Voronoi.Overlay.Product

/-!
# A product test with additive length and the larger of the two prices
-/

namespace Voronoi.Overlay

open Finset Exponent Exponent.Count Timeline
open scoped Classical
noncomputable section

variable {α β E F : Type} [Fintype α] [LinearOrder α]
variable {M N : Finset (Finset α)} {H : Finset (α × α)}
variable {i j : Finset α} {e : α × α} {m n b c d L C q : ℕ} {K R J a : ℝ}
variable {u : Finset α → E} {v : Finset α → F}

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace F]

theorem Test.compose (p : Test M u c K C) (k : 2 ≤ K)
    (q : ∀ i ∈ M, Test (fiber M u i) v b K L) :
    ∃ w : Finset α → E × F, Test M w (b+1+c) K (max C L) ∧
      ∀ i j, w i = w j → u i = u j ∧ v i = v j := by
  obtain ⟨R,_,cap⟩ := radius v
  obtain ⟨a,pos,sep⟩ := separate u R
  let z := fun i => a • u i
  have on (i) (m : i ∈ M) : Test (fiber M z i) v b K L :=
    (q i m).sub fun j l => mem_filter.mpr ⟨(mem_filter.mp l).1,injective pos (mem_filter.mp l).2⟩
  have x (i j) (n : z i ≠ z j) := sep i j fun e => n (congrArg (a • ·) e)
  exact ⟨_,(p.dilate pos).product k on x cap,fun _ _ h =>
    ⟨injective pos (congrArg Prod.fst h),congrArg Prod.snd h⟩⟩

end
end Voronoi.Overlay
