import Voronoi.WideRows.Price
import Voronoi.DiameterBoxes.Caps
import Voronoi.LocalBits.Pieces

/-!
# Rescaling a contact box while retaining the original radius bands
-/

namespace Voronoi.EqualBoxes

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys TurnKeys GraphCopies PlaneCopies Tier RadialKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q : R3} {σ : Bool → Bool}
variable {I I' : Finset S.label} {l l' : S.label}
variable {p : Finset S.label → R3 × ℝ} {w : Finset S.label → ℝ} {Y : Z → R3}
variable {B η ε C : ℝ} {T' : CoreTable.Table S Z n}
variable {D₀ : DiameterRows.Scheme d} {F₀ : Finset (Finset S.label)}

theorem normal_units (O : R3) (p₀ : 0 < D) (I : Finset S.label) (x : S.label) :
    normal (S.inUnits O p₀) I x = normal S I x := by
  change ((S.L x).inUnits O D).normal (Site.moved O D (S.X I)) (S.r I/D) = _
  rw [Site.normal,Site.inUnits_residual,smul_smul,inv_div,div_eq_mul_inv]
  rw [mul_right_comm,mul_inv_cancel₀ p₀.ne',one_mul]
  rfl

theorem norm_units (O : R3) (p₀ : 0 < D) (I : Finset S.label) (x : S.label) :
    ‖(S.inUnits O p₀).Q I x‖ = dist (S.Q I x) O / D := by
  change ‖((S.L x).inUnits O D).foot (Site.moved O D (S.X I))‖ = _
  rw [Site.inUnits_foot,Site.moved,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p₀),
    dist_eq_norm,div_eq_inv_mul]
  rfl

theorem band_of_units {z : Finset S.label → R3} (p₀ : 0 < D)
    (r : KeyNet.Normals (S.inUnits O p₀) 2 z) (u : Breadth.BandGap 4 S)
    (m : I ∈ S.M) (l : I' ∈ S.M) (e : z I = z I') : Guard.band S I = Guard.band S I' := by
  have cmp {i j} (a : i ∈ S.M) (b : j ∈ S.M) (q : z i = z j) : S.r j < 4*S.r i := by
    have x : S.r j/D < 4*(S.r i/D) := r.radius a b q
    rwa [← mul_div_assoc,div_lt_div_iff_of_pos_right p₀] at x
  rcases lt_trichotomy (Guard.band S I) (Guard.band S I') with t|t|t
  · exact ((cmp m l e).not_ge (u _ m _ l t)).elim
  · exact t
  exact ((cmp l m e.symm).not_ge (u _ l _ m t)).elim

end
end Voronoi.EqualBoxes
