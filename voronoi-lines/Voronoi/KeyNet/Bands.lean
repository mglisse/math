import Voronoi.KeyNet.Normals

/-!
# A normal position determines the radius band after a constant partition
-/

namespace Voronoi.KeyNet

open Finset Exponent Exponent.Count Exponent.Nearest ContactOrder Travel
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {D H M K c : ℝ} {U N O P Q B : R3}
variable {p z : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}

theorem Normals.radius (v : Normals S D p) (m : I ∈ S.M) (l : I' ∈ S.M)
    (e : p I = p I') : S.r I' < 4*S.r I := by
  have b := v.same _ m _ l e
  unfold Travel.scale at b
  rw [← mul_div_assoc,div_le_div_iff₀ (S.positive_r _ m) (S.positive_r _ l)] at b
  apply lt_of_mul_lt_mul_left _ v.pos.le
  linarith only [b,mul_pos v.pos (S.positive_r _ m)]

theorem Normals.band (v : Normals S D p) (g : Breadth.BandGap 4 S)
    (m : I ∈ S.M) (l : I' ∈ S.M) (e : p I = p I') : Guard.band S I = Guard.band S I' := by
  rcases lt_trichotomy (Guard.band S I) (Guard.band S I') with t|t|t
  · exact False.elim ((v.radius m l e).not_ge (g _ m _ l t))
  · exact t
  exact False.elim ((v.radius l m e.symm).not_ge (g _ l _ m t))

end
end Voronoi.KeyNet
