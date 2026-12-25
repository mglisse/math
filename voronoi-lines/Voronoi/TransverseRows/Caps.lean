import Voronoi.TransverseRows.Price

/-!
# Removing the band separation and the normal cap
-/

namespace Voronoi.TransverseRows

open Finset Exponent Exponent.Count Exponent.Nearest Tier RadialKeys
open scoped Classical
noncomputable section

variable {d n m b h L k q : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H J K c ε η τ θ : ℝ} {D₀ : DiameterRows.Scheme d}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q}
variable {P : Sample R3 (some d) → Prop}

def Narrow (H : ℝ) (S : Sample R3 (some d)) := ∀ i ∈ S.M, H*S.d i ≤ S.r i

theorem caps (hereditary : ∀ S, P S → ∀ M (m : M ⊆ S.M), P (S.within M m))
    (p : Guard.Bound (fun S => P S ∧ Prepared D₀ H J S) (Rate .height 1)) :
    ∃ K, Guard.Bound (fun S => P S ∧ Narrow K S) (Rate .height 1) := by
  obtain ⟨c,ε,η,B,g,small,high⟩ := setup D₀ J
  obtain ⟨b,r⟩ := Breadth.normal_cost (χ:=some d) g
  obtain ⟨f,s,y⟩ := p
  let K := max H (max (EqualBoxes.floor D₀) (4/c))
  have p₁ : H ≤ K := le_max_left ..
  have p₂ : EqualBoxes.floor D₀ ≤ K := le_trans (le_max_left ..) (le_max_right ..)
  have p₃ : 4 ≤ c*K := (div_le_iff₀' g.pos).mp (le_trans (le_max_right ..) (le_max_right ..))
  refine ⟨K,_,(Rate.const b).mul s,r (f:=f) y ?_ ?_⟩
  · intro S w i m
    linarith only [mul_le_mul_of_nonneg_right p₃ (S.positive_d _ m).le,
      mul_le_mul_of_nonneg_left (w.2 _ m) g.pos.le]
  intro S w M sub n bands
  have large (l : ℝ) (h : l ≤ K) (i) (m : i ∈ M) : l*S.d i ≤ S.r i :=
    (mul_le_mul_of_nonneg_right h (S.positive_d _ (sub m)).le).trans (w.2 _ (sub m))
  have gap (l : ℝ) (h : l ≤ B) : Breadth.BandGap l (S.within M sub) :=
    fun _ m _ b e => (mul_le_mul_of_nonneg_right h
      (S.positive_r _ (sub m)).le).trans (bands _ m _ b e)
  exact ⟨hereditary _ w.1 _ sub,⟨large _ p₂,
    fun _ m _ u _ l _ v => (n _ m _ u _ l _ v).trans small,gap _ (by linarith only [g.high])⟩,
    large _ p₁,gap _ high⟩

end
end Voronoi.TransverseRows
