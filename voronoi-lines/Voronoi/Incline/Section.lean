import Voronoi.Incline.Frame

/-!
# Using one transverse plane for the origins of signed station
-/

namespace Voronoi.Incline

open Finset Exponent Departure
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j k : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f g : Frame R3} {L S : ι → Site R3} {Z : ι → R3} {h : Site R3}
variable {n m q l : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {s t x y r w A H K B D U R M ε δ θ η ρ σ α β τ γ : ℝ}
variable {X Y O Q N T W p u v z : R3}

/-- The selected point is the intersection with the plane normal
to the axis through O. -/
def base (f : Frame R3) (O : R3) (h : Site R3) : R3 :=
  h.atStation (inner ℝ (O-h.p) f.e / inner ℝ h.u f.e)

theorem base_on (f : Frame R3) (O : R3) (h : Site R3) :
    h.foot (base f O h) = base f O h := by simp only [base,Site.foot,Site.station_at]

theorem front (near : ‖h.u-f.e‖ ≤ 1/2) : 0 < inner ℝ h.u f.e := by
  have a := abs_real_inner_le_norm (h.u-f.e) f.e
  rw [inner_sub_left,f.ee,f.norme,mul_one] at a
  linarith only [near,(abs_le.mp a).1]

theorem plane (near : ‖h.u-f.e‖ ≤ 1/2) (O : R3) :
    inner ℝ (base f O h) f.e = inner ℝ O f.e := by
  rw [base,Site.atStation,inner_add_left,real_inner_smul_left,div_mul_cancel₀ _ (front near).ne',
    inner_sub_left]
  ring

/-- Distances on the section plane and distances to the line
are comparable, even for arbitrarily close directions. -/
theorem on_plane (near : ‖h.u-f.e‖ ≤ 1/2) (here : inner ℝ Y f.e = inner ℝ O f.e) :
    ‖Y-base f O h‖ ≤ 2*‖h.foot Y-Y‖ := by
  let Z := base f O h
  have perp : inner ℝ f.e (Y-Z) = 0 := by
    rw [real_inner_comm,inner_sub_left,here,plane near O,sub_self]
  have v := abs_real_inner_le_norm (h.u-f.e) (Y-Z)
  rw [inner_sub_left,perp,sub_zero,inner_sub_right] at v
  have a := travel_norm h Z Y
  rw [base_on,Departure.travel,Site.station,Site.station] at a
  change ‖Y-Z‖ ≤ _
  rw [norm_sub_rev (h.foot Y)]
  linarith only [v,a,mul_le_mul_of_nonneg_right near (norm_nonneg (Y-Z)),
    norm_sub_le_norm_sub_add_norm_sub Y (h.foot Y) Z]

theorem flat (f : Frame R3) (O : R3) {a b : Site R3}
    (l : ‖a.u-f.e‖ ≤ 1/2) (r : ‖b.u-f.e‖ ≤ 1/2) :
    dist (base f O a) (base f O b) ≤ 2*‖offset a b (base f O a)‖ := by
  rw [dist_eq_norm,offset,base_on]
  exact on_plane r (plane l O)

theorem from_plane (near : ‖h.u-f.e‖ ≤ 1/2) (X O : R3) :
    ‖h.foot X-base f O h‖ ≤ 3*‖h.foot X-O‖ := by
  have u := on_plane (O:=O) near rfl
  have z : ‖h.foot O-O‖ ≤ ‖h.foot X-O‖ := by
    rw [norm_sub_rev,norm_sub_rev (h.foot X)]
    exact le_of_sq_le_sq (h.closest O (h.station X)) (norm_nonneg _)
  linarith only [u,z,norm_sub_le_norm_sub_add_norm_sub (h.foot X) O (base f O h)]

theorem projected_length (f : Frame R3) (O X : R3) {a b : Site R3}
    (l : ‖a.u-f.e‖ ≤ 1/2) (r : ‖b.u-f.e‖ ≤ 1/2) :
    dist (base f O a) (base f O b) ≤
      2*(‖b.foot X-a.foot X‖ + ‖a.foot X-base f O a‖*‖a.u-b.u‖) := by
  let Z := base f O a
  let s := Departure.travel a Z X
  let Y := b.foot X - s • b.u
  have onSite : b.foot Y = Y := by
    have d : Y = b.atStation (b.station X-s) := by
      unfold Y Site.foot Site.atStation
      module
    rw [d,Site.foot,Site.station_at]
  have z := travel_eq a Z X
  rw [base_on] at z
  have v : Y-Z = b.foot X-a.foot X + s • (a.u-b.u) := by
    rw [smul_sub,← show a.foot X-Z = s • a.u from z]
    unfold Y
    abel
  refine (flat f O l r).trans (mul_le_mul_of_nonneg_left
    ((offset_le (base_on f O a) onSite).trans ?_) (by norm_num))
  rw [norm_sub_rev _ Y,v]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,Real.norm_eq_abs,show s = Departure.travel a Z X from rfl,travel_norm,base_on]

end
end Voronoi.Incline
