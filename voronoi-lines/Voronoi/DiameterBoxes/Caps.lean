import Voronoi.DiameterBoxes.Price
import Voronoi.Breadth.Caps

/-!
# Removing the normal and radius-band restrictions for high centers
-/

namespace Voronoi.DiameterBoxes

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys Travel KeyNet Tier Budget DiameterRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {D H M K c ε η θ : ℝ} {U N O P Q B : R3}
variable {p z : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}
variable {F₀ : Finset (Finset S.label)} {A : Scheme d}

def High (H : ℝ) (S : Sample R3 (some d)) :=
  ∀ i ∈ S.M, S.d i ∈ Set.Icc (1:ℝ) 2 ∧ H ≤ S.r i

theorem high (d : ℕ) :
    ∃ H, 1 ≤ H ∧ Guard.Bound (χ:=some d) (High H) (Rate .height 1) := by
  obtain ⟨A⟩ := DiameterRows.build d
  let c := min A.c (1/1000)
  have pc : 0 < c := lt_min A.reset.size.pos (by norm_num)
  have tiny : 1000*c ≤ 1 := by linarith only [show c ≤ 1/1000 from min_le_right _ _]
  obtain ⟨ε,η,J,g⟩ := Breadth.Setup.make pc tiny
  obtain ⟨b,r⟩ := Breadth.normal_cost (χ:=some d) g
  obtain ⟨f,s,y⟩ := price A
  let H := max (1000000*PoleRows.bound A.M) (8/c)
  have l : 1000000*PoleRows.bound A.M ≤ H := le_max_left _ _
  have u : 8 ≤ c*H := (div_le_iff₀' pc).mp (le_max_right _ _)
  have one : 1 ≤ H := by unfold PoleRows.bound at l; linarith only [A.reset.size.large,l]
  refine ⟨H,one,_,(Rate.const b).mul s,r (f:=f) y ?_ ?_⟩
  · intro S w i m
    linarith only [(w _ m).1.2,u,mul_le_mul_of_nonneg_left (w _ m).2 pc.le]
  intro S w I sub n bands
  refine ⟨fun _ m => l.trans (w _ (sub m)).2,fun _ m => (w _ (sub m)).1,
    fun _ m _ b _ r _ t => (n _ m _ b _ r _ t).trans (min_le_left _ _),?_⟩
  intro i m j b e
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [g.high]) (S.positive_r _ (sub m)).le)
    (bands i m j b e)

end
end Voronoi.DiameterBoxes
