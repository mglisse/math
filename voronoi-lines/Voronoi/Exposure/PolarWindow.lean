import Voronoi.Exposure.Tracking

/-!
# Preserving the direction and normalized height of a mixed observation
-/

namespace Voronoi.Exposure

open Finset Exponent Exponent.Nearest Set Filter
open scoped Classical Topology
noncomputable section

open Count Log Log.Panel
variable {d q n b m D k : ℕ} {S : Sample R3 (some d)} {G : TestGraph S q}
variable {Y : Layout S} {safe : Safety S} {W V : Finset S.label} {i j : S.label}
variable {δ ξ K H M R : ℝ} {N X O P Q T : R3} {L U : Fin n → ℝ}
open Exponent.Height Exponent.Mixed Log.Arc
namespace Parabolic
variable {v e e₁ e₂ : R3} {p t w C c η l u J μ σ : ℝ} {a : ℕ → ℝ} {r : Mixed.Ratios C c η}
variable {x y : S.label}

def Range (N v : R3) (l u δ H c K ξ : ℝ) (X : R3) :=
  ∃ t ∈ Icc (l-δ) (u+δ), ∃ (w : R3) (G : ℝ), Mixed.Polar N X w t H G ∧
    ‖w-v‖ ≤ 2*ξ ∧ 2*(c/2) ≤ G ∧ G ≤ (2*K)/2

theorem window (p : 0 < δ) (pc : 0 < c) (pk : 0 < K) (px : 0 < ξ)
    (b : S.rad N W ∈ Icc l u)
    (f : Mixed.Polar N (S.X W) (S.T N W) (S.rad N W) H (H*S.Z N W/S.rad N W^2))
    (near : ‖S.T N W-v‖ ≤ ξ)
    (low : 2*c ≤ H*S.Z N W/S.rad N W^2) (high : H*S.Z N W/S.rad N W^2 ≤ K/2)
    (i j : S.label) (V : Finset S.label) :
    ∀ᶠ Y in 𝓝 (start S), Range N v l u δ H c K ξ (Y.2 (W,i,j,V)) := by
  let Z := fun Y : Layout S => Y.2 (W,i,j,V)
  let t := fun Y => ‖h N (Z Y)‖
  let a := fun Y => H*z N (Z Y)/t Y^2
  have cz : Continuous Z := by unfold Z; fun_prop
  have ch := ((h N).continuous.comp cz).continuousAt (x:=start S)
  have ct : ContinuousAt t (start S) := ch.norm
  have pt : 0 < t (start S) := f.pt
  have ca : ContinuousAt a (start S) := ((continuousAt_const (y:=H)).mul
    ((z N).continuous.comp cz).continuousAt).div (ct.pow 2) (pow_ne_zero _ pt.ne')
  have cv : ContinuousAt (fun Y => ‖Frame.direction (h N (Z Y))-v‖) (start S) :=
    (((ct.inv₀ pt.ne').smul ch).sub continuousAt_const).norm
  have dx : ξ < 2*ξ := by linarith
  have dc : 2*(c/2) < 2*c := by linarith
  have dk : K/2 < (2*K)/2 := by linarith only [pk]
  filter_upwards [Outer.near p ct b,ct.eventually_const_lt pt,
    cv.eventually_lt_const (near.trans_lt dx),ca.eventually_const_lt (dc.trans_le low),
    ca.eventually_lt_const (high.trans_lt dk)] with Y w q e s r
  refine ⟨t Y,w,Frame.direction (h N (Z Y)),a Y,
    ⟨f.unit,Frame.dir_unit q,q,f.ph,Frame.dir_eq q,?_⟩,e.le,s.le,r.le⟩
  have ph := f.ph
  change z N (Z Y) = t Y^2/H*(H*z N (Z Y)/t Y^2)
  field_simp

def Seen (S : Sample R3 (some d)) (N v : R3) (H c K ξ l u : ℝ) (W : Finset S.label) :=
  S.rad N W ∈ Icc l u ∧
  Mixed.Polar N (S.X W) (S.T N W) (S.rad N W) H (H*S.Z N W/S.rad N W^2) ∧
  ‖S.T N W-v‖ ≤ ξ ∧ 2*c ≤ H*S.Z N W/S.rad N W^2 ∧ H*S.Z N W/S.rad N W^2 ≤ K/2

def Room (Y : Layout S) (N v e₁ e₂ : R3) (x y : S.label) (p H c K ξ δ : ℝ)
    (L U : Fin n → ℝ) :=
  (c ≤ offset N H p (S.L x)-offset N H p (S.L y) →
    c/2 ≤ offset N H p (Y.1 x)-offset N H p (Y.1 y)) ∧
  (∀ k i, Track N e₁ p H K ξ (L k) (U k) (S.L i) →
    Track N e₁ p H (2*K) (2*ξ) (L k) (U k) (Y.1 i)) ∧
  (∀ k i, Track N e₂ p H K ξ (L k) (U k) (S.L i) →
    Track N e₂ p H (2*K) (2*ξ) (L k) (U k) (Y.1 i)) ∧
  ∀ k W i j V, Seen S N v H c K ξ (L k) (U k) W →
    Range N v (L k) (U k) δ H c K ξ (Y.2 (W,i,j,V))

theorem prepare (x y : S.label) (N v e₁ e₂ : R3) (p H : ℝ) (pd : 0 < δ)
    (pc : 0 < c) (pk : 0 < K) (px : 0 < ξ) (pl : ∀ k, 0 < L k) (U : Fin n → ℝ) :
    ∀ᶠ Y in 𝓝 (start S), Room Y N v e₁ e₂ x y p H c K ξ δ L U := by
  simp only [Room,eventually_and,eventually_all]
  refine ⟨anchor _ _ pc,fun k i => travel _ (pl k) px pk,fun k i => travel _ (pl k) px pk,?_⟩
  rintro k W i j V ⟨b,f,g,a,h⟩
  exact window pd pc pk px b f g a h i j V

end Parabolic

end
end Voronoi.Exposure
