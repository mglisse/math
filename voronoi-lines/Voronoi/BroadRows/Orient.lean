import Voronoi.CourseCount.Parts
import Voronoi.Breadth.Count

/-!
# Choosing a common orientation at bounded cost
-/

namespace Voronoi.BroadRows

open Finset Exponent Exponent.Count Exponent.Nearest Tier Breadth Bundle
open scoped Classical
noncomputable section

variable {d n m b h L k q j : ℕ} {S : Sample R3 (some d)}
variable {a A B C D G H J R K c ε η τ θ : ℝ} {D₀ : DiameterRows.Scheme d}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q}
variable {P : Sample R3 (some d) → Prop}
variable {χ : Option ℕ}

theorem cap (pc : 0 < c)
    (aligned : Guard.Bound (χ:=χ) (fun S => Spread S τ ∧ Aligned S c) (Rate .height 1)) :
    Guard.Bound (χ:=χ) (Cap τ c) (Rate .height 1) := by
  have facing : Guard.Bound (χ:=χ) (fun S => ∃ N, Spread (orient S N) τ ∧ Aligned (orient S N) c) (Rate .height 1) := by
    obtain ⟨f,s,h⟩ := aligned
    exact ⟨f,s,fun S ⟨N,l⟩ => h (orient S N) l⟩
  obtain ⟨m,r,small⟩ := mesh R3 1 (div_pos pc (by norm_num : (0:ℝ) < 4))
  refine BandCost.layers facing (Rate.const m) ?_
  rintro S ⟨q,b⟩
  obtain ⟨x,d⟩ := S.choose_role 0
  let f := fun i => r (S.L (x i)).u
  refine ⟨Fin m,f,(card_le_univ _).trans (by simp),?_⟩
  intro i _
  let N := (S.L (x i)).u
  have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have near (j) (w : j ∈ (S.piece f i).M) (y) (e : y ∈ j) :
      ‖((S.L y).face N).u-N‖ ≤ c/2 := by
    have v := small _ _ (S.L (x j)).unit.le (S.L (x i)).unit.le (mem_fiber.mp w).2
    rw [← dist_eq_norm] at v
    rw [face_gap _ (S.L (x i)).unit]
    exact (gap_triangle _ (S.L (x j)).u _).trans (by
      linarith only [v,b _ (sub w) _ e _ (d _ (sub w)).1])
  refine ⟨N,spread_orient (S:=S.piece f i) (fun _ m => q _ (sub m)) N,?_⟩
  intro j m y h k v z t
  change ‖((S.L y).face N).u-((S.L z).face N).u‖ ≤ c
  have r := norm_sub_le_norm_sub_add_norm_sub ((S.L y).face N).u N ((S.L z).face N).u
  rw [norm_sub_rev N] at r
  linarith only [r,near j m y h,near k v z t]

end
end Voronoi.BroadRows
