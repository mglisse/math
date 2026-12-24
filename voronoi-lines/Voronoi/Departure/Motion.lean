import Voronoi.Departure.Bracket

/-!
# A farther neighbor forces travel along the first line
-/

namespace Voronoi.Departure

open Exponent Axial
open scoped Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} {i j k l a b c d : Site E}
variable {u v w p q z X Y Z O P Q U V : E}
variable {x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}

def Moves (i : Site E) (Z X : E) (A : ℝ) :=
  travel i Z X ≤ -(A/1000000)

structure Short (i j : Site E) (Z X : E) (A : ℝ) : Prop where
  move : |travel i Z X| ≤ A/10
  gap : ‖offset i j Z‖ ≤ A/10
  chord : ‖j.foot X-i.foot X‖ ≤ A/10

/-- At the observation of ij, test a competitor k with a larger
projected direction than j. Use earlier and later small observations
of ik to bound its projected offset by interpolation. -/
theorem move_or_short (b : Pair f i j Z t) (d : Pair f i k Z t)
    (h : Ray f i X t x r) (tie : j.score X = i.score X) (win : k.score X ≤ i.score X)
    (pos : 0 < A) (pg : 0 < γ) (scale : γ * view f t (j.u-i.u) ≤ t)
    (flat : γ = 1 ∨ A ≤ 2*‖offset i j Z‖)
    (good : Local i j Z t r (travel i Z X)) (a : Local i k Z t r (travel i Z X))
    (le : view f t (j.u-i.u) ≤ view f t (k.u-i.u))
    (p : Bracket f i k Z t (A/1000000000000*γ)) :
    Moves i Z X (A*γ) ∨ Short i j Z X A := by
  by_cases q : Moves i Z X (A*γ)
  · exact .inl q
  have w := d.shift a h win p (le_of_not_ge q) (by positivity)
  have z := mul_le_mul_of_nonneg_left le h.pr.le
  rcases flat with rfl|gap
  · rw [mul_one] at w
    refine .inr ⟨?_,?_,?_⟩
    · linarith only [w,mul_pos h.pr d.pos,pos]
    · linarith only [w,z,b.long_offset good h tie,pos]
    · linarith only [w,z,b.long_chord good h tie,pos]
  linarith only [w,z,b.scaled_offset good h tie pg scale,
    mul_le_mul_of_nonneg_left gap pg.le,mul_pos pos pg]

theorem move_of_offset (pos : 0 < A) (a : Moves i Z X A ∨ Short i j Z X A)
    (g : A ≤ ‖offset i j Z‖) : Moves i Z X A :=
  a.resolve_right fun b => by linarith only [b.gap,g,pos]

theorem short_distance (pos : 0 < A) (a : Short i j Z X A) (b : Short j i O X A)
    (iz : i.foot Z = Z) (jo : j.foot O = O) (d : A ≤ ‖Z-O‖) : False := by
  have u := a.move
  have v := b.move
  rw [travel_norm,iz,norm_sub_rev] at u
  rw [travel_norm,jo] at v
  have q := a.chord
  rw [norm_sub_rev] at q
  linarith only [norm_sub_le_norm_sub_add_norm_sub Z (i.foot X) O,
    norm_sub_le_norm_sub_add_norm_sub (i.foot X) (j.foot X) O,u,v,q,d,pos]

end
end Voronoi.Departure
