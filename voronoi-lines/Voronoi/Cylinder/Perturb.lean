import Voronoi.Cylinder.Turn
import Voronoi.Departure.Straddle

/-!
# Preserving the product bound under a generic perturbation
-/

namespace Voronoi.Cylinder

open Finset Exponent Departure Reach
open Axial (view)
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j k : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f g : Frame R3} {L L' : ι → Site R3} {Z : ι → R3} {h : Site R3}
variable {n m q l : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {s t x y r w A H K B D U R M S ε δ θ η ρ σ α β τ γ : ℝ}
variable {X Y O Q N T W p u v z : R3}
variable {C : Gauge} {G : ι → ι → Prop} {u₀ v₀ : Fin n}

open Filter
open scoped Topology

/-- The non-strict geometric estimates are stable under simultaneous
changes of the lines and the marked point. Supply the strict wins
after deciding which labels to test. -/
theorem Sphere.nearby (w : Sphere V L O N S i j (ε/4) X r θ)
    (m : θ ∈ Set.Icc A B) (pe : 0 < ε) (pa : 0 < A) :
    ∀ᶠ z : (ι → Site R3) × R3 in 𝓝 (L,X), ∀ U : Finset ι,
      (z.1 j).score z.2 = (z.1 i).score z.2 →
      (∀ k ∈ U, k ≠ i → k ≠ j → (z.1 k).score z.2 < (z.1 i).score z.2) →
      ∃ s t, Sphere U z.1 O N (2*S) i j ε z.2 s t ∧ t ∈ Set.Icc (A/2) (2*B) := by
  let R (z : (ι → Site R3) × R3) := (z.1 i).residual z.2
  let b (z) := dist (Frame.direction (R z)) N
  let J := (L,X)
  have size : ‖R J‖ = r := w.length
  have angle : b J = θ := by
    unfold b Frame.direction
    rw [size]
    exact w.turn
  have pr : 0 < ‖R J‖ := size.symm ▸ w.pos
  have pw := mul_pos w.pos (pa.trans_le m.1)
  have ps := pw.trans_le w.reach
  have ct (k) : Continuous (fun z : (ι → Site R3) × R3 => (z.1 k).foot z.2) := by
    unfold Site.foot Site.atStation Site.station
    fun_prop
  have cr : ContinuousAt R J := (continuous_snd.sub (ct i)).continuousAt
  have cb : ContinuousAt b J :=
    ((cr.norm.inv₀ pr.ne').smul cr).dist continuousAt_const
  have short : 2*S*‖(L j).foot X-(L i).foot X‖ < ε*(‖R J‖*b J)^2 := by
    rw [size,angle]
    linarith only [w.product,mul_pos pe (sq_pos_of_pos pw)]
  have near : ‖(L i).foot X-O‖ < 2*S := by linarith only [w.pin,ps]
  have wide : ‖R J‖*b J < 2*S := by rw [size,angle]; linarith only [w.reach,ps]
  have start : A/2 < b J := by rw [angle]; linarith only [pa,m.1]
  have stop : b J < 2*B := by rw [angle]; linarith only [m.1,m.2,pa]
  have chord := (continuousAt_const.mul ((ct j).sub (ct i)).norm.continuousAt).eventually_lt
    (continuousAt_const.mul ((cr.norm.mul cb).pow 2)) short
  have pin := ((ct i).sub continuous_const).norm.continuousAt (x:=J) |>.eventually_lt_const near
  filter_upwards [continuousAt_const.eventually_lt cr.norm pr,continuousAt_const.eventually_lt cb start,
    cb.eventually_lt_const stop,(cr.norm.mul cb).eventually_lt_const wide,pin,chord]
    with z p l r y h c U tie strict
  exact ⟨_,_,⟨p,rfl,rfl,y.le,h.le,c.le,tie,strict⟩,l.le,r.le⟩

theorem Across.perturb (h : Across V L O N S i j (ε/4) A B)
    (distinct : Arbitrary.Distinct L) (ne : i ≠ j) (pe : 0 < ε) (pa : 0 < A) :
    ∀ᶠ L' in 𝓝 L, Across V L' O N (2*S) i j ε (A/2) (2*B) := by
  obtain ⟨X,r,θ,w,m⟩ := h
  let J := (L,X)
  let win (L' : ι → Site R3) (Y : R3) :=
    ∀ k ∈ V, k ≠ i → k ≠ j → (L' k).score Y < (L' i).score Y
  have strict : ∀ᶠ z : (ι → Site R3) × R3 in 𝓝 J, win z.1 z.2 := by
    have f (i) : Continuous (fun z : (ι → Site R3) × R3 => (z.1 i).score z.2) := by
      unfold Site.score Site.station
      fun_prop
    refine V.eventually_all.mpr fun k a => ?_
    by_cases v : k ≠ i ∧ k ≠ j
    · exact (((f k).continuousAt (x:=J)).eventually_lt (f i).continuousAt
        (w.strict k a v.1 v.2)).mono fun _ e _ _ => e
    · exact Eventually.of_forall fun _ p q => (v ⟨p,q⟩).elim
  let Q (L' : ι → Site R3) (Y : R3) := (L' j).score Y = (L' i).score Y →
    Across V L' O N (2*S) i j ε (A/2) (2*B)
  have keep : ∀ᶠ z in 𝓝 J, Q z.1 z.2 := by
    filter_upwards [w.nearby m pe pa,strict] with z h s a
    exact ⟨z.2,h V a s⟩
  filter_upwards [straddle distinct ne.symm w.tie (P:=Q) keep] with L' v
  obtain ⟨Y,g,e⟩ := v
  exact g e

end
end Voronoi.Cylinder
