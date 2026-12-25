import Voronoi.RadialKeys.Clock
import Voronoi.Exponent.LargeDiameter

/-!
# A view from the anchor of one pair
-/

namespace Voronoi.WideRows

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

def view (S : Sample R3 (some d)) (O : R3) (i : Finset S.label) :=
  (S.d i)⁻¹ • (S.X i-O)

/-- Empty balls force every new contact away from a reference
point. Only two normalized centers have to be close. -/
theorem advance (m : I ∈ S.M) (l : I' ∈ S.M) (v : 2*S.d I ≤ S.d I')
    (c : ‖view S O I-view S O I'‖ < 1/16) (u : l' ∈ I') :
    S.d I/4 < ‖S.Q I' l'-O‖ := by
  obtain ⟨x,hx,p⟩ := (S.s.mark _ m).far O
  change S.d I/2 ≤ dist (S.Q I x) O at p
  rw [dist_eq_norm] at p
  have r := S.positive_d _ m
  exact Pressure.separated_direction (S.X I-O) (S.X I'-O) (S.Q I x-O) (S.Q I' l'-O)
    (C:=1) r v r one_pos (by rw [one_mul]) p (by rw [mul_one]; exact c)
    (by simpa only [sub_sub_sub_cancel_right] using Sample.ball m hx I' l')
    (by simpa only [sub_sub_sub_cancel_right] using Sample.ball l u I x)

theorem bounded (m : I ∈ S.M) (v : S.r I ≤ C*S.d I)
    (q : ∀ x ∈ I, ‖S.Q I x-O‖ ≤ 201*S.d I) : ‖view S O I‖ ≤ C+201 := by
  obtain ⟨x,hx,_⟩ := Sample.far m
  have p := S.positive_d _ m
  have r : ‖S.X I-S.Q I x‖ = S.r I := (S.s.mark _ m).radius _ hx
  rw [view,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),
    ← div_eq_inv_mul,div_le_iff₀ p]
  linarith only [norm_sub_le_norm_sub_add_norm_sub (S.X I) (S.Q I x) O,r,v,q _ hx]

end
end Voronoi.WideRows
