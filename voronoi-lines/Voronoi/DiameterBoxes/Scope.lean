import Voronoi.DiameterRows.Build
import Voronoi.BoxKeys.Fees
import Voronoi.LocalKeys.Pieces

/-!
# A high diameter band may be translated independently in each box
-/

namespace Voronoi.DiameterBoxes

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys Travel KeyNet Tier Budget DiameterRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {D H M K c ε η θ : ℝ} {U N O P Q B : R3}
variable {p z : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}
variable {F₀ : Finset (Finset S.label)} {A : Scheme d}

structure Scope (A : Scheme d) (S : Sample R3 (some d)) : Prop where
  tall : ∀ i ∈ S.M, 1000000*PoleRows.bound A.M ≤ S.r i
  diam : ∀ i ∈ S.M, S.d i ∈ Set.Icc (1:ℝ) 2
  common : Breadth.Common S A.c
  bands : Breadth.BandGap 4 S

namespace Scope
variable (v : Scope A S)
include v

theorem sub (b : F₀ ⊆ S.M) : Scope A (S.within F₀ b) :=
  ⟨fun _ m => v.tall _ (b m),fun _ m => v.diam _ (b m),
    fun _ m _ f _ n => v.common _ (b m) _ f _ (b n),fun _ m _ n => v.bands _ (b m) _ (b n)⟩

theorem shift (O : R3) : Scope A (S.inUnits O one_pos) := by
  let Y := S.inUnits O one_pos
  have r (i) : Y.r i = S.r i := div_one _
  have s (i) : Y.d i = S.d i := div_one _
  have g (i) : Guard.band Y i = Guard.band S i := congrArg Dyadic.idx (r i)
  change Scope A Y
  refine ⟨?_,?_,?_,?_⟩
  · intro i m
    rw [r]
    exact v.tall _ m
  · intro i m
    rw [s]
    exact v.diam _ m
  · intro i m x h j l y k
    rw [Guard.normal_shift,Guard.normal_shift]
    exact v.common _ m _ h _ l _ k
  intro i m j l
  rw [r,r,g,g]
  exact v.bands _ m _ l

end Scope

end
end Voronoi.DiameterBoxes
