import Voronoi.ThinSamples.Data

/-!
# Common caps and a fixed gap between radius bands
-/

namespace Voronoi.ThinSamples

open Finset Exponent Exponent.Count Exponent.Nearest Tier Budget Orders Short Transverse ContactOrder Breadth Paths
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H K M R c ε η δ ξ z : ℝ} {N : R3}
variable {P : Sample R3 (some d) → Prop} {D₀ : DiameterRows.Scheme d}
variable {a t : Finset S.label → ℝ}

theorem frames (p : Setup c ε η R) (pc : c ≤ D₀.c) (cap : EqualBoxes.floor D₀*c ≤ 1)
    (her : NamedPrice.Hereditary P)
    (bound : Guard.Bound (fun S => P S ∧ Framed D₀ c S) (Rate .height 1)) :
    Guard.Bound (fun S => P S ∧ Directed c S) (Rate .height 1) := by
  obtain ⟨K,r⟩ := normal_cost (χ:=some d) p
  obtain ⟨f,s,h⟩ := bound
  refine ⟨_,(Rate.const K).mul s,r (f:=f) h ?_ ?_⟩
  · rintro S ⟨_,a,t,m,u,_⟩ i mi
    exact narrow m u mi
  rintro S ⟨w,a,t,m,u,dir,v⟩ I sub n bands
  have gap (l : ℝ) (h : l ≤ R) : BandGap l (S.within I sub) :=
    fun _ mi _ mj e => (mul_le_mul_of_nonneg_right h
      (S.positive_r _ (sub mi)).le).trans (bands _ mi _ mj e)
  refine ⟨her _ w _ sub,⟨?_,fun _ mi _ x _ mj _ y => (n _ mi _ x _ mj _ y).trans pc,
    gap 4 (by linarith only [p.high])⟩,a,t,m.sub sub,fun _ mi => u _ (sub mi),
    fun _ mi _ x _ mj => dir _ (sub mi) _ x _ (sub mj),fun _ mi => v _ (sub mi),n,
    gap 0 (by linarith only [p.high])⟩
  intro i mi
  have pf := zero_lt_one.trans_le (EqualBoxes.floor_pos D₀)
  change EqualBoxes.floor D₀*S.d i ≤ S.r i
  linarith only [mul_le_mul_of_nonneg_left (narrow m u (sub mi)) pf.le,
    mul_le_mul_of_nonneg_right cap (S.positive_r _ (sub mi)).le,S.positive_r _ (sub mi)]

end
end Voronoi.ThinSamples
