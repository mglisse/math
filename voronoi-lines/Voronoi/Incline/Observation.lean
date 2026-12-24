import Voronoi.Incline.Direction

/-!
# Strict pairs viewed from a pole
-/

namespace Voronoi.Incline

open Finset Exponent Departure
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j k : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f g : Frame R3} {L S : ι → Site R3} {Z : ι → R3} {h : Site R3}
variable {n m q l : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {s t x y r w A H K B D U R M ε δ θ η ρ σ α β τ γ : ℝ}
variable {X Y O Q N T W p u v z : R3}

/-- Angle measured by distance on the unit sphere. H is the common
upper scale for the angle between the two inward normals. -/
structure Observation (V : Finset ι) (L : ι → Site R3) (O N : R3) (i j : ι)
    (ε H : ℝ) (X u : R3) (r θ : ℝ) : Prop where
  pos : 0 < r
  unit : ‖u‖ = 1
  eq : (L i).residual X = r • u
  angle : ‖u-N‖ = θ
  chord : ‖(L j).foot X-(L i).foot X‖ ≤ ε*r*H
  travel : ‖(L i).foot X-O‖*H ≤ ε*r*θ^2
  tie : (L j).score X = (L i).score X
  strict : ∀ ⦃k⦄, k ∈ V → k ≠ i → k ≠ j → (L k).score X < (L i).score X

def Step (V : Finset ι) (L : ι → Site R3) (O N : R3) (i j : ι) (ε H s t : ℝ) :=
  ∃ X u r θ, Observation V L O N i j ε H X u r θ ∧ θ ∈ Set.Icc s t

namespace Observation
variable (a₀ : Observation V L O N i j ε H X u r θ)
include a₀

theorem same {P : Finset ι} (sub : P ⊆ V) (eq : ∀ a, (L a).Same (S a)) :
    Observation P S O N i j ε H X u r θ := by
  refine ⟨a₀.pos,a₀.unit,?_,a₀.angle,?_,?_,?_,?_⟩
  · rw [Site.residual,(eq i).foot,← Site.residual,a₀.eq]
  · rw [(eq j).foot,(eq i).foot]
    exact a₀.chord
  · rw [(eq i).foot]
    exact a₀.travel
  · rw [(eq j).score,(eq i).score,a₀.tie]
  intro k mk d e
  rw [(eq k).score,(eq i).score]
  exact a₀.strict (sub mk) d e

theorem perpendicular : inner ℝ (L i).u u = 0 := by
  have v := (L i).residual_orth X
  rw [a₀.eq,real_inner_smul_right] at v
  exact (mul_eq_zero.mp v).resolve_left a₀.pos.ne'

theorem perturb (m : k = i ∨ k = j) (p : 0 < ε) (d : 0 < H) :
    ‖(L k).residual X - r • u‖ ≤ ε*r*H := by
  rw [← a₀.eq,Site.residual,Site.residual,sub_sub_sub_cancel_left]
  rcases m with rfl|rfl
  · rw [sub_self,norm_zero]
    exact (mul_pos (mul_pos p a₀.pos) d).le
  rw [norm_sub_rev]
  exact a₀.chord

theorem small (m : k = i ∨ k = j) (p : 0 < ε) (d : 0 < H) :
    |inner ℝ (L k).u u| ≤ ε*H := by
  have e := (abs_real_inner_le_norm (L k).u _).trans
    (mul_le_mul_of_nonneg_left (a₀.perturb m p d) (norm_nonneg _))
  rw [(L k).unit,one_mul,inner_sub_right,Site.residual_orth,zero_sub,abs_neg,
    real_inner_smul_right,abs_mul,abs_of_pos a₀.pos] at e
  apply le_of_mul_le_mul_left _ a₀.pos
  linarith only [e]

end Observation

end
end Voronoi.Incline
