import Voronoi.AngleRules.Height

/-!
# Two reference columns suffice for the exclusion
-/

namespace Voronoi.AngleRules

open Finset Exponent Exponent.Count Exponent.Nearest Angular AngularScale OffsetRules
open scoped Classical
noncomputable section

variable {E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a b c d i j h l y z x : α} {F G : α → α → Prop}
variable {W : Finset (α × α)} {L : α → Site E} {f : Frame E}
variable {ε K θ : ℝ} {H X w : α → α → ℝ}

namespace Trial
variable (s : Trial W F f L ε K θ H X)
include s

theorem three (xb : (x,b) ∈ W) (xd : (x,d) ∈ W) (xz : (x,z) ∈ W) (yj : (y,j) ∈ W)
    (bd : offset L b < offset L d) (dz : offset L d < offset L z)
    (lo : offset L y ≤ offset L b) (hi : offset L z ≤ offset L j)
    (xy : statistic f L θ x < statistic f L θ y) : False := by
  obtain ⟨_,ad,ax⟩ := s.ref xd
  obtain ⟨_,az,cx⟩ := s.ref xz
  have t := s.ordered xd xb bd
  have q := s.unequal xd xb t
  have lower : ‖(L y).p‖ ≤ 10000*ratioAt f L θ x b := by
    have m := q.later (s.sub xb)
    unfold offset at lo
    linarith only [lo,m,norm_nonneg (L b).p]
  have upper := q.separation az (s.sub xz) (s.sub xd) cx (s.ordered xz xd dz)
  exact q.exclude ad (s.sub xd) (s.sub xb) (s.sub yj) ax t xy lower
    (upper.le.trans (hi.trans (q.later (s.sub yj)).le))

end Trial

end
end Voronoi.AngleRules
