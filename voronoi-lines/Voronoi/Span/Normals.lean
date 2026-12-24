import Voronoi.Span.Wide

/-!
# Selecting similar normal vectors
-/

namespace Voronoi.Span

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {N O Z X Y U : R3} {c δ ε η J L R K T D : ℝ}
variable {b n m q k h : ℕ} {P : Angles χ} {f g x y : ℕ → ℕ} {V : ℕ → Motion χ}
open Tier
attribute [local instance] Exposure.geometry
open Breadth Travel Transverse ContactOrder

theorem directed (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels) (u : Setup c ε η J)
    (low : 100*c ≤ (P.atQ 0).δ) : Guard.Bound (χ:=χ) (Directed P c) (Rate μ 2) := by
  refine by_normals u (Road.outer pv pz) ?_ ?_
  · rintro S ⟨T,D,a,t,U,v,_⟩ i m
    linarith only [v.toMeasurements.short m,
      mul_le_mul_of_nonneg_right (v.small _ m) (S.positive_r _ m).le,
      mul_pos (v.pa _ m) (S.positive_r _ m)]
  rintro S ⟨T,D,a,t,U,v,h,l⟩ I sub cap bands
  refine ⟨T,D,U,(v.thin l).strides.sub sub,⟨h.unit,fun _ m => h.near _ (sub m)⟩,v.pos,v.cost,
    fun _ m => v.short _ (sub m),?_,?_⟩
  · intro i m j b e
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [u.high]) (S.positive_r _ (sub m)).le)
      (bands i m j b e)
  intro i m x k j b y d
  exact (cap i m x k j b y d).trans (show c ≤ (P.atQ 0).δ/8 by linarith only [u.pos,low])

end
end Voronoi.Span
