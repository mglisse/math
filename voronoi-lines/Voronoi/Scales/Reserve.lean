import Voronoi.Scales.Spacing

/-!
# The first observation controls transverse deviations on its edge
-/

namespace Voronoi.Scales

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {b d r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {a : ℝ → ℝ} {t : Finset S.label → ℝ} {A₀ : Finset R3} {g : Frame K A₀}
variable {m l₀' : ℕ}
variable {tag : Keys S n} {axis : Fin n → R3}

namespace Plan
variable (p : Plan S K c ε η J a t w tag axis)
include p

/-- Both stations at the earlier observation are small. Transport its
transverse bound to any station of the first line of norm at most s. -/
theorem reuse (m : k ∈ S.M) (hz : z ∈ k) (hu : u ∈ k)
    (low : w k ≤ s) (base : ‖S.Q k z‖ ≤ s) (now : ‖S.Q i z‖ ≤ s)
    (l : j ∈ S.M) (high : s ≤ w j) :
    ‖(S.L u).residual (S.Q i z)‖ ≤ 50*a (t j)*s := by
  have ps := (p.pos m).trans_le low
  have r := p.units m l (by linarith only [low,high,ps])
  have n : ‖S.Q i z-S.Q k z‖ ≤ 2*s := by
    linarith only [norm_sub_le (S.Q i z) (S.Q k z),now,base]
  have z₀ : Height.h (S.L z).u (S.Q i z-S.Q k z) = 0 := by
    change Height.h (S.L z).u ((S.L z).foot (S.X i)-(S.L z).foot (S.X k)) = _
    rw [map_sub,Bundle.offset,Bundle.offset,sub_self]
  have a₀ := Bundle.projection (S.L u).unit (S.L z).unit (S.Q i z-S.Q k z)
  rw [z₀,norm_zero,zero_add] at a₀
  have b := a₀.trans (mul_le_mul (p.near _ m _ hu _ hz) n (norm_nonneg _)
    (mul_pos (by norm_num) (p.pa m)).le)
  rw [← Bundle.residual (S.L u) (S.X k)]
  change ‖Height.h (S.L u).u (S.Q i z-S.Q k u)‖ ≤ _
  rw [← sub_add_sub_cancel (S.Q i z) (S.Q k z) (S.Q k u),map_add]
  refine (norm_add_le _ _).trans ?_
  linarith only [b,p.across _ m _ hu _ hz,mul_le_mul_of_nonneg_right r ps.le,
    mul_le_mul_of_nonneg_left ((p.lower _ m).trans low) (p.pa m).le,mul_pos ps (p.pa l)]

theorem outer_pin (hit : S.Hit i x y) (first : z = x ∨ z = y)
    (near : ‖S.Q i z‖ ≤ s) (small : s ≤ (ε/100000)*w i)
    (earlier : S.Hit k x y) (low : w k ≤ s)
    (base : ∀ u, u = x ∨ u = y → ‖S.Q k u‖ ≤ s) :
    Pinned S a t w ε s i x y z := by
  refine ⟨⟨hit,first,near,?_,small⟩,?_⟩
  · intro u e
    exact ((S.L u).sizes (S.X k)).1.trans (base u e)
  intro u e j l h
  exact p.reuse earlier.mem (earlier.mem_of first) (earlier.mem_of e) low
    (base _ first) near l h

end Plan

end
end Voronoi.Scales
