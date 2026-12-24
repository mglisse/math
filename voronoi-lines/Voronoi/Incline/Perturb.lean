import Voronoi.Incline.Schedule

/-!
# The angular test survives perturbation of arbitrary distinct lines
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
variable {C : Gauge} {k₀ : Fin n}

open Filter
open scoped Topology

/-- Only the angular interval and the tolerance are enlarged.
The plane point O, pole N, and angular budget H do not change. -/
theorem Step.perturb (h : Step V L O N i j (ε/2) H x y)
    (distinct : Arbitrary.Distinct L) (ne : i ≠ j) (pe : 0 < ε) (pH : 0 < H) (px : 0 < x) :
    ∀ᶠ S in 𝓝 L, Step V S O N i j ε H (x/2) (2*y) := by
  obtain ⟨X,u,r,θ,w,m⟩ := h
  let R (z : (ι → Site R3) × R3) := (z.1 i).residual z.2
  let b (z) := ‖Frame.direction (R z)-N‖
  let J := (L,X)
  have size : ‖R J‖ = r := by
    change ‖(L i).residual X‖ = _
    rw [w.eq,norm_smul,Real.norm_eq_abs,abs_of_pos w.pos,w.unit,mul_one]
  have angle : b J = θ := by
    unfold b Frame.direction
    rw [size]
    change ‖r⁻¹ • (L i).residual X-N‖ = _
    rw [w.eq,smul_smul,inv_mul_cancel₀ w.pos.ne',one_smul,w.angle]
  have pr : 0 < ‖R J‖ := size.symm ▸ w.pos
  have ct (k) : Continuous (fun z : (ι → Site R3) × R3 => (z.1 k).foot z.2) := by
    unfold Site.foot Site.atStation Site.station
    fun_prop
  have cr : ContinuousAt R J := (continuous_snd.sub (ct i)).continuousAt
  have cb : ContinuousAt b J :=
    (((cr.norm.inv₀ pr.ne').smul cr).sub continuousAt_const).norm
  have short : ‖(L j).foot X-(L i).foot X‖ < ε*‖R J‖*H := by
    rw [size]
    linarith only [w.chord,mul_pos (mul_pos pe w.pos) pH]
  have close : ‖(L i).foot X-O‖*H < ε*‖R J‖*(b J)^2 := by
    rw [size,angle]
    linarith only [w.travel,mul_pos (mul_pos pe w.pos) (sq_pos_of_pos (px.trans_le m.1))]
  have start : x/2 < b J := by rw [angle]; linarith only [px,m.1]
  have stop : b J < 2*y := by rw [angle]; linarith only [m.1,m.2,px]
  let win (S : ι → Site R3) (Y : R3) :=
    ∀ k ∈ V, k ≠ i → k ≠ j → (S k).score Y < (S i).score Y
  have strict : ∀ᶠ z : (ι → Site R3) × R3 in 𝓝 J, win z.1 z.2 := by
    have f (i) : Continuous (fun z : (ι → Site R3) × R3 => (z.1 i).score z.2) := by
      unfold Site.score Site.station
      fun_prop
    refine V.eventually_all.mpr fun k a => ?_
    by_cases v : k ≠ i ∧ k ≠ j
    · exact (((f k).continuousAt (x:=J)).eventually_lt (f i).continuousAt
        (w.strict a v.1 v.2)).mono fun _ e _ _ => e
    · exact Eventually.of_forall fun _ p q => (v ⟨p,q⟩).elim
  have chord := ((ct j).sub (ct i)).norm.continuousAt.eventually_lt
    ((continuousAt_const.mul cr.norm).mul continuousAt_const) short
  have travel := (((ct i).sub continuous_const).norm.continuousAt.mul continuousAt_const).eventually_lt
    ((continuousAt_const.mul cr.norm).mul (cb.pow 2)) close
  let Q (S : ι → Site R3) (Y : R3) :=
    let z := (S,Y)
    0 < ‖R z‖ ∧ x/2 < b z ∧ b z < 2*y ∧
    ‖(S j).foot Y-(S i).foot Y‖ < ε*‖R z‖*H ∧
    ‖(S i).foot Y-O‖*H < ε*‖R z‖*(b z)^2 ∧ win S Y
  have keep : ∀ᶠ z in 𝓝 J, Q z.1 z.2 :=
    (continuousAt_const.eventually_lt cr.norm pr).and ((continuousAt_const.eventually_lt cb start).and
      ((cb.eventually_lt_const stop).and (chord.and (travel.and strict))))
  filter_upwards [straddle distinct ne.symm w.tie (P:=Q) keep] with S v
  obtain ⟨Y,⟨p,l,r,c,z,g⟩,e⟩ := v
  exact ⟨Y,_,_,_,⟨p,Frame.dir_unit p,Frame.dir_eq p,rfl,c.le,z.le,e,g⟩,l.le,r.le⟩

end
end Voronoi.Incline
