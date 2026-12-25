import Voronoi.ShortRows.Choose

/-!
# Splitting off samples with all chords long
-/

namespace Voronoi.ShortRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Tier Soft
open scoped Classical
noncomputable section

variable {d n m b h L J k q j : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H K M R c ε η δ ξ z : ℝ} {N : R3}
variable {a t a₀ t₀ : Finset S.label → ℝ} {D₀ : S.label → Prop}
variable {χ : Option ℕ}

open ShortPairs

theorem exposed (d : ℕ) (pk : 1 ≤ K) :
    Guard.Bound (χ:=some d) (Soft.Eligible K) (Rate .height 1) := by
  have k := one_pos.trans_le pk
  obtain ⟨B,h,v⟩ := PathCharts.patches d
  let A := 64000000*Soft.scale B*K
  have t₀ : Threshold K A B := by
    refine ⟨pk,?_,h,le_rfl⟩
    unfold A Soft.scale
    linarith only [mul_pos h k,k]
  obtain ⟨η,p,b,t⟩ := v (2*A) (by linarith only [t₀.pk])
  refine BandCost.pair (SeparatedRows.exposed d (by positivity : 0 < η/K)) (ShortRows.selected t₀ b t) ?_
  intro S h
  let g (i : Finset S.label) := ∀ x ∈ i, ∀ y ∈ i, x ≠ y →
    (η/K)*S.d i ≤ ShortPairs.length S i x y
  let f (i) := decide (g i)
  refine ⟨f,?_⟩
  intro i _
  have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  by_cases e : f i = true
  · left
    intro j x y m
    have d : g j := of_decide_eq_true ((mem_fiber.mp m.mem).2.trans e)
    exact (d x m.left y m.right m.ne).trans_eq (Clusters.length_dist S j x y)
  right
  intro j m
  have z : ¬g j := fun r => e ((mem_fiber.mp m).2.symm.trans (decide_eq_true r))
  unfold g at z
  push Not at z
  obtain ⟨u,l,v,r,d,s⟩ := z
  obtain ⟨x,y,c⟩ := Clusters.minimum (sub m)
  obtain ⟨w,n,a⟩ := c.omit pk (h _ (sub m)).2
  have tiny : K*ShortPairs.length S j x y ≤ η*S.d j := by
    have l' := (c.least ⟨sub m,l,r,d⟩).trans s.le
    rw [div_mul_eq_mul_div] at l'
    rw [mul_comm]
    exact (le_div_iff₀ k).mp l'
  have cut : Clusters.Cut S K η j x y w := ⟨c,n,tiny,by
    unfold Soft.factor at b
    linarith only [b,mul_pos (sq_pos_of_pos k) p,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ k.le t₀.high 2) p.le],pk,a⟩
  exact ⟨(h _ (sub m)).1,x,y,w,cut.sub sub m⟩

end
end Voronoi.ShortRows
