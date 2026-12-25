import Voronoi.FreeTravel.Pressure

/-!
# Grouping normals and dyadic radius bands
-/

namespace Voronoi.FreeTravel

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Tier
open scoped Classical
noncomputable section

variable {d n m b h : ℕ} {S : Sample R3 (some d)}
variable {i j : Finset S.label} {I : Finset (Finset S.label)}
variable {a t : Finset S.label → ℝ} {x y : S.label}
variable {U N : R3} {c ε η J H D K R M θ : ℝ} {f g : ℕ → ℕ}

def Directed (M c : ℝ) (S : Sample R3 (some d)) :=
  ∃ H D a t U, Pressure S M c H D a t ∧ Travel.Cap S U ∧ Paths.Near S a

theorem directed (u : Setup c ε η J) (v : 10000 ≤ M) (l : c ≤ min θ (1/8))
    (p : Guard.Bound (χ:=some d) (fun S => ∃ U D H, TravelBoxes.Scope S U D H M θ)
      (Rate .height 1)) :
    Guard.Bound (χ:=some d) (Directed M c) (Rate .height 1) := by
  obtain ⟨K,r⟩ := normal_cost (χ:=some d) u
  obtain ⟨f,s,h⟩ := p
  refine ⟨_,(Rate.const K).mul s,r (f:=f) h ?_ ?_⟩
  · rintro S ⟨T,D,a,t,U,w,_⟩ i m
    linarith only [w.toMeasurements.short m,
      mul_le_mul_of_nonneg_right (w.small _ m) (S.positive_r _ m).le,
      mul_pos (w.pa _ m) (S.positive_r _ m)]
  rintro S ⟨T,D,a,t,U,w,g,b⟩ I sub cap bands
  refine ⟨U,D,T,(w.thin v b).strides.sub sub,⟨g.unit,fun _ m => g.near _ (sub m)⟩,
    w.pos,w.cost,fun _ m => w.short _ (sub m),fun _ m => w.large v (sub m),
    fun _ m _ b _ n _ l₀ => (cap _ m _ b _ n _ l₀).trans l,?_⟩
  intro i m j b e
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [u.high]) (S.positive_r _ (sub m)).le)
    (bands i m j b e)

end
end Voronoi.FreeTravel
