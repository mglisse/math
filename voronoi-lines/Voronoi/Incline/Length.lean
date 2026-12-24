import Voronoi.Incline.Bundle

/-!
# How much travel the observed chord permits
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
variable {C : Gauge} {k₀ : Fin n}

namespace Observation
variable (a₀ : Observation V L O N i j C.ε H X u r θ)
variable (B₀ : Bundle C V L f H U) (mi : i ∈ V)
variable (low : H ≤ θ)
include a₀ B₀ low

omit B₀ in
theorem short : ‖(L j).foot X-(L i).foot X‖ ≤ C.ε*r*θ :=
  a₀.chord.trans (mul_le_mul_of_nonneg_left low (mul_pos C.pos a₀.pos).le)

theorem position (m : k = i ∨ k = j) (mk : k ∈ V) :
    ‖(L k).foot X-base f O (L k)‖*H ≤ 6*C.ε*r*θ^2 := by
  have p := mul_pos C.pos a₀.pos
  have e := mul_le_mul_of_nonneg_right (from_plane (B₀.half mk) X O) B₀.pos.le
  rcases m with rfl|rfl
  · linarith only [e,a₀.travel,mul_nonneg p.le (sq_nonneg θ)]
  have l := norm_sub_le_norm_sub_add_norm_sub ((L k).foot X) ((L i).foot X) O
  linarith only [e,a₀.travel,mul_le_mul_of_nonneg_right a₀.chord B₀.pos.le,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ B₀.pos.le low 2) p.le,
    mul_le_mul_of_nonneg_right l B₀.pos.le]

theorem length (a : i ∈ V) (b : j ∈ V) (high : θ ≤ U) :
    dist (base f O (L i)) (base f O (L j)) ≤ 1000*C.ε*r*θ := by
  have p := B₀.pos.trans_le low
  have v : θ*‖(L i).u-(L j).u‖ ≤ 80*H := by
    have d := norm_sub_le_norm_sub_add_norm_sub (L i).u f.e (L j).u
    rw [norm_sub_rev f.e] at d
    linarith only [mul_le_mul_of_nonneg_left d B₀.upper.le,B₀.spread a,B₀.spread b,
      mul_le_mul_of_nonneg_right high (norm_nonneg ((L i).u-(L j).u)),
      mul_le_mul_of_nonneg_right C.tiny B₀.pos.le,B₀.pos]
  have z : ‖(L i).foot X-base f O (L i)‖*‖(L i).u-(L j).u‖ ≤ 480*C.ε*r*θ := by
    apply le_of_mul_le_mul_left _ p
    linarith only [mul_le_mul_of_nonneg_left v (norm_nonneg ((L i).foot X-base f O (L i))),
      a₀.position B₀ low (.inl rfl) a]
  linarith only [projected_length f O X (B₀.half a) (B₀.half b),z,
    a₀.short low,mul_pos (mul_pos C.pos a₀.pos) p]

end Observation

end
end Voronoi.Incline
