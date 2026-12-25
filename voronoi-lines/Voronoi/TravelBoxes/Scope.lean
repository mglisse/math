import Voronoi.NormalRows.Build
import Voronoi.BoxKeys.Fees
import Voronoi.LocalKeys.Pieces

/-!
# All the contacts fit in one box after an outer position is fixed
-/

namespace Voronoi.TravelBoxes

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys Travel KeyNet Tier Budget
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {D H M K c : ℝ} {U N O P Q B : R3}
variable {p z : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}
variable {F₀ : Finset (Finset S.label)}

structure Scope (S : Sample R3 (some d)) (U : R3) (D H M c : ℝ) : Prop where
  strides : Strides S H
  cap : Cap S U
  pos : 0 < D
  cost : 1000000*M*D ≤ H
  short : ∀ i ∈ S.M, S.d i ≤ D
  large : ∀ i ∈ S.M, 100000*D ≤ S.r i
  common : Breadth.Common S (min c (1/8))
  bands : Breadth.BandGap 4 S

namespace Scope
variable (v : Scope S U D H M c)
include v

theorem sub (b : F₀ ⊆ S.M) : Scope (S.within F₀ b) U D H M c :=
  ⟨v.strides.sub b,⟨v.cap.unit,fun _ l => v.cap.near _ (b l)⟩,v.pos,v.cost,
    fun _ l => v.short _ (b l),fun _ l => v.large _ (b l),
    fun _ l _ u _ m => v.common _ (b l) _ u _ (b m),
    fun _ l _ m => v.bands _ (b l) _ (b m)⟩

theorem shift (O : R3) : Scope (S.inUnits O one_pos) U D H M c := by
  let Y := S.inUnits O one_pos
  have r (i) : Y.r i = S.r i := div_one _
  have s (i) : Y.d i = S.d i := div_one _
  have g (i) : Guard.band Y i = Guard.band S i := congrArg Dyadic.idx (r i)
  change Scope Y U D H M c
  refine ⟨v.strides.shift O,⟨v.cap.unit,v.cap.near⟩,v.pos,v.cost,?_,?_,?_,?_⟩
  · intro i m
    rw [s]
    exact v.short _ m
  · intro i m
    rw [r]
    exact v.large _ m
  · intro i m x h j l y k
    rw [Guard.normal_shift,Guard.normal_shift]
    exact v.common _ m _ h _ l _ k
  intro i m j l
  rw [r,r,g,g]
  exact v.bands _ m _ l

end Scope

end
end Voronoi.TravelBoxes
