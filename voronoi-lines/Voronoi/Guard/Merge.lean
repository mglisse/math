import Voronoi.Guard.Connect

/-!
# An obstruction to height growth joins the two marks
-/

namespace Voronoi.Guard

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Nearby
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {N O X Y U V : R3}
variable {K H ξ C c η δ M R τ B : ℝ} {D n m k b q : ℕ} {u v f : ℕ → ℕ}
variable {i j s l : Finset S.label} {x y : S.label}
variable {A J ρ ζ γ θ α : ℝ}
variable {P : Angles χ} {F : Finset (Finset S.label)}
variable {z : Finset S.label → R3} {g : Finset S.label → Finset S.label}
variable {L : Finset (R3 × ℝ)} {𝒢 : Anchors.Grid L} {w : R3 × ℝ → ℕ}

variable (p : Tuning P A H B K c M γ ρ)
include p

theorem very_small : 20100*γ ≤ ρ :=
  (mul_le_mul_of_nonneg_right p.large p.pg.le).trans p.scale

/-- This uses the window at *every* protected contact of j. In particular
the contact near the origin need not be the chosen contact z j. -/
theorem merge (w : Patch A H S) (a : Sites K ρ S z) (u : Joined S z 𝒢 ρ g)
    (e : Clash (S.inUnits O one_pos) (4*K) γ ρ i j) : g i = g j := by
  obtain ⟨x,hx,t⟩ := e.small
  have n : j ∈ S.M := e.right.mem
  have m : i ∈ S.M := e.left.mem
  have guard : Protected S ρ j x :=
    (protect p (w.shift O) e.toPair (t.trans (mul_le_mul_of_nonneg_right
      p.short e.right.pd.le))).back
  apply Eq.symm
  apply u.join n m (same_band p w a e).symm (x:=(S.Q j x,0)) ⟨x,hx,guard,rfl⟩
  have tiny : 100000*(S.d i/1) ≤ ρ*(S.d j/1) := e.short
  rw [div_one,div_one] at tiny
  have s : ‖(S.inUnits O one_pos).Q j x‖ ≤ γ*(S.d j/1) := t
  rw [Sample.shift,div_one] at s
  rw [vertical _ m]
  refine max_le ?_ (by linarith only [tiny,S.positive_d _ m])
  obtain ⟨y,hy,_,eq⟩ := a.contact i m
  have h : ‖(S.inUnits O one_pos).Q i y‖ ≤ 201*(S.d i/1) := e.left.size _ hy
  rw [Sample.shift,div_one,← eq] at h
  linarith only [h,s,tiny,dist_triangle_right (z i) (S.Q j x) O,
    mul_le_mul_of_nonneg_right (very_small p) (S.positive_d _ n).le,
    mul_pos p.pg (S.positive_d _ n),S.positive_d _ m]

end
end Voronoi.Guard
