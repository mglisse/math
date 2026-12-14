import Voronoi.Transverse.Power

/-!
# Comparing the quantity d² divided by distance for a repeated pair
-/

namespace Voronoi.Transverse

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t r d n m k b q a L : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3} {G : TestGraph S q} {N : R3}
variable {K H p ξ C c η δ M R : ℝ} {D : ℕ}
variable {τ ε B D₀ : ℝ} {u v X Y U V : R3} {i j : Finset S.label} {x y : S.label}

/-- Only the large tested foot is needed for the angular scale at a mixed pair. -/
structure Reading (S : Sample R3) (i : Finset S.label) (x y : S.label)
    (K η ε : ℝ) : Prop where
  hit : S.Hit i x y
  pose : Pose S i
  transverse : Across K (S.L x).u (S.L y).u
  small : ‖S.Q i x‖ ≤ η/4*S.d i
  large : η*S.d i ≤ ‖S.Q i y‖
  base : ∀ l, l = x ∨ l = y → ‖(S.L l).p‖ ≤ ε*S.d i

structure Ratios (K η ε B : ℝ) : Prop where
  pk : 0 < K
  pe : 0 < η
  small : η ≤ 1
  thin : ε ≤ η/4
  short : 10000*K*ε ≤ η^2
  cost : 250000 ≤ η^2 * B

theorem error (u v W Z : R3) (h : ‖u‖ ≤ M) (g : ‖v‖ ≤ M) :
    2*inner ℝ (u-v) W - 2*inner ℝ (u-v) Z ≤ 4*M*‖W-Z‖ := by
  have t := (real_inner_le_norm (u-v) (W-Z)).trans
    (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add h g)) (norm_nonneg _))
  rw [inner_sub_right] at t
  linarith only [t]

theorem Ratios.big (t : Ratios K η ε B) : 1 ≤ B := by
  have a : η^2 ≤ 1 := by nlinarith only [t.pe,t.small]
  by_contra! h
  linarith only [t.cost,a,mul_le_mul_of_nonneg_left h.le (sq_nonneg η)]

theorem Ratios.peel (t : Ratios K η ε B) (h : Reading S i x y K η ε)
    (k : Reading S j x y K η ε) (cap : ‖view S i-view S j‖ ≤ 1) :
    2*inner ℝ ((S.L x).p-(S.L y).p) (view S j) -
    2*inner ℝ ((S.L x).p-(S.L y).p) (view S i) ≤ η^2/4 * (mass S i+mass S j) := by
  let R := min (ε*S.d i) (ε*S.d j)
  have f (l) (u : l = x ∨ l = y) : ‖(S.L l).p‖ ≤ R := le_min (h.base _ u) (k.base _ u)
  have pos := (norm_nonneg _).trans (f x (.inl rfl))
  refine (error _ _ _ _ (f _ (.inl rfl)) (f _ (.inr rfl))).trans ?_
  have w : ‖view S j-view S i‖ ≤ K*(402*aperture S i+402*aperture S j) := by
    rw [norm_sub_rev]
    exact (h.transverse _ _ h.pose.unit k.pose.unit cap).trans
      (mul_le_mul_of_nonneg_left (by
        change aim S i x+aim S i y+aim S j x+aim S j y ≤ _
        linarith only [h.pose.projection h.hit.left,h.pose.projection h.hit.right,
          k.pose.projection k.hit.left,k.pose.projection k.hit.right]) t.pk.le)
  have v := add_le_add (mul_le_mul_of_nonneg_right (min_le_left (ε*S.d i) (ε*S.d j))
    h.pose.ap.le) (mul_le_mul_of_nonneg_right (min_le_right (ε*S.d i) (ε*S.d j))
    k.pose.ap.le)
  have a : R*(aperture S i+aperture S j) ≤ ε*(mass S i+mass S j) := by
    rw [mul_add,mul_add,mass,mass,← mul_assoc,← mul_assoc]
    exact v
  have m := add_pos h.pose.ma k.pose.ma
  have z : 1608*K*ε ≤ η^2/4 := by
    linarith only [t.short,sq_nonneg η]
  linarith only [mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ 4*R),
    mul_le_mul_of_nonneg_left a t.pk.le,mul_le_mul_of_nonneg_right z m.le]

theorem Ratios.compare (t : Ratios K η ε B) (h : Reading S i x y K η ε)
    (k : Reading S j x y K η ε) (cap : ‖view S i-view S j‖ ≤ 1) :
    mass S j ≤ B*mass S i := by
  have a := k.pose.gap k.hit k.small k.large
    ((k.base _ (.inr rfl)).trans (mul_le_mul_of_nonneg_right t.thin k.pose.pd.le))
  have b := h.pose.power h.hit.right (y:=x) ((h.base _ (.inl rfl)).trans
    (mul_le_of_le_one_left h.pose.pd.le (by linarith only [t.thin,t.small])))
  have c := mul_nonneg h.pose.length.le (sq_nonneg (aim S i x))
  have d : η^2 ≤ 1 := by nlinarith only [t.pe,t.small]
  apply le_of_mul_le_mul_left _ (pow_pos t.pe 2)
  linarith only [a,b,c,t.peel h k cap,mul_le_mul_of_nonneg_right d h.pose.ma.le,
    mul_le_mul_of_nonneg_right t.cost h.pose.ma.le,h.pose.ma]

end
end Voronoi.Transverse
