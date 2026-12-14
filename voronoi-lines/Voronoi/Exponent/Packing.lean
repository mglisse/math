import Voronoi.Exponent.MarkBound
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Uniform finite packing at arbitrary radii

Scale a ball to a fixed compact ball. If every set of ℓ points
has diameter at least a/4, the number of points in any ball of
radius K a is at most C(K) ℓ. No bound on coordinate sizes is used.
-/

namespace Voronoi.Exponent.Spatial

open Finset
open scoped Classical

variable {E : Type*} [MetricSpace E] {S T : Finset E} {x y : E} {a : ℝ} {ℓ : ℕ}

noncomputable def width (S : Finset E) := Metric.diam (S : Set E)

theorem nonneg (S : Finset E) : 0 ≤ width S := Metric.diam_nonneg

theorem dist_le (hx : x ∈ S) (hy : y ∈ S) : dist x y ≤ width S :=
  Metric.dist_le_diam_of_mem S.finite_toSet.isBounded hx hy

theorem positive (size : 1 < S.card) : 0 < width S := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp size
  exact (dist_pos.mpr ne).trans_le (dist_le hx hy)

theorem width_le (pa : 0 ≤ a) (h : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ a) : width S ≤ a :=
  Metric.diam_le_of_forall_dist_le pa h

theorem monotone (h : S ⊆ T) : width S ≤ width T :=
  Metric.diam_mono (coe_subset.mpr h) T.finite_toSet.isBounded

def Spaced (S : Finset E) (ℓ : ℕ) (a : ℝ) : Prop :=
  ∀ T ⊆ S, T.card = ℓ → a ≤ 4*width T

theorem Spaced.thin (s : Spaced S ℓ a) (sub : T ⊆ S) (small : 4*width T < a) :
    T.card < ℓ := by
  by_contra! h
  obtain ⟨U,hu⟩ := powersetCard_nonempty.mpr h
  obtain ⟨b,c⟩ := mem_powersetCard.mp hu
  linarith only [s U (b.trans sub) c,monotone b,small]

def Packing (E : Type*) [MetricSpace E] (K : ℝ) (D : ℕ) : Prop :=
  ∀ (ℓ : ℕ) (a : ℝ), 0 < a → ∀ (x : E) (S : Finset E),
    (∀ y ∈ S, dist y x ≤ K*a) → Spaced S ℓ a → S.card ≤ D*ℓ

section Normed

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem normalized (a : ℝ) (pa : 0 < a) (x y z : F) :
    dist (a⁻¹ • (y-x)) (a⁻¹ • (z-x)) = dist y z/a := by
  rw [dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr pa),dist_eq_norm,div_eq_inv_mul]

theorem packing (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    (K : ℝ) : ∃ D : ℕ, Packing F K D := by
  obtain ⟨U,_,fin,cover⟩ := (isCompact_closedBall (0:F) K).finite_cover_balls
    (by norm_num : (0:ℝ) < 1/16)
  refine ⟨fin.toFinset.card,?_⟩
  intro ℓ a pa x S near step
  let f (y : F) := a⁻¹ • (y-x)
  let part (u : F) := S.filter fun y => dist (f y) u < 1/16
  have sub : S ⊆ fin.toFinset.biUnion part := by
    intro y hy
    have mem : f y ∈ Metric.closedBall (0:F) K := by
      rw [Metric.mem_closedBall,dist_zero_right]
      unfold f
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pa),← dist_eq_norm,
        ← div_eq_inv_mul,div_le_iff₀ pa]
      exact near y hy
    obtain ⟨u,hu,inc⟩ := Set.mem_iUnion₂.mp (cover mem)
    exact mem_biUnion.mpr ⟨u,fin.mem_toFinset.mpr hu,mem_filter.mpr ⟨hy,inc⟩⟩
  refine (card_le_card sub).trans (Storage.union_card_le _ _ ?_)
  intro u _
  apply Nat.le_of_lt (step.thin (filter_subset _ _ : part u ⊆ S) ?_)
  have size : width (part u) ≤ a/8 := by
    refine width_le (by positivity) ?_
    intro y hy z hz
    have ay := (mem_filter.mp hy).2
    have az := (mem_filter.mp hz).2
    have bound : dist (f y) (f z) ≤ 1/8 := by
      linarith only [ay,az,dist_triangle_right (f y) (f z) u]
    rw [show dist (f y) (f z) = dist y z/a from normalized a pa x y z,
      div_le_iff₀ pa] at bound
    linarith only [bound]
  linarith only [size,pa]

end Normed

end Voronoi.Exponent.Spatial
