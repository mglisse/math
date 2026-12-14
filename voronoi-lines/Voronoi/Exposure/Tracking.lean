import Voronoi.Exposure.Outer
import Voronoi.Log.MixedBand

/-!
# Numerical bounds for the mixed test over a closed interval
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

def Track (N e : R3) (p H K ξ l u : ℝ) (i : Site R3) :=
  |offset N H p i| ≤ K ∧ ∀ t ∈ Icc l u, Nearby N e i t H ξ

theorem travel (i : S.label) (pl : 0 < l) (px : 0 < ξ) (pk : 0 < K)
    (b : Track N e p H K ξ l u (S.L i)) :
    ∀ᶠ Y in 𝓝 (start S), Track N e p H (2*K) (2*ξ) l u (Y.1 i) := by
  have off : Continuous (fun Y : Layout S => |offset N H p (Y.1 i)|) := by
    unfold offset
    fun_prop
  have g : ∀ᶠ Y in 𝓝 (start S), ∀ t ∈ Icc l u, Nearby N e (Y.1 i) t H (2*ξ) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually ?_
    intro t ht
    have pt := pl.trans_le ht.1
    have o : ContinuousAt (fun z : Layout S × ℝ => ‖(z.1.1 i).p‖/z.2) (start S,t) := by
      exact ContinuousAt.div (by fun_prop) continuousAt_snd pt.ne'
    have r : Continuous (fun z : Layout S × ℝ => |rate N z.2 H (z.1.1 i)|) := by
      unfold rate
      fun_prop
    have a : Continuous (fun z : Layout S × ℝ => ‖h N (z.1.1 i).u-e‖) := by fun_prop
    have f := b.2 t ht
    have ex : ξ < 2*ξ := by linarith
    filter_upwards [o.eventually_lt_const (f.off.trans_lt ex),
      (r.continuousAt (x:=(start S,t))).eventually_lt_const (f.tilt.trans_lt ex),
      (a.continuousAt (x:=(start S,t))).eventually_lt_const (f.angle.trans_lt ex)] with _ q r s
    exact ⟨f.axis,q.le,r.le,s.le⟩
  have bound : K < 2*K := by linarith
  filter_upwards [off.continuousAt.eventually_lt_const (b.1.trans_lt bound),g] with Y f q
  exact ⟨f.le,q⟩

theorem anchor (x y : S.label) (pc : 0 < c)
    (g : c ≤ offset N H p (S.L x)-offset N H p (S.L y)) :
    ∀ᶠ Y in 𝓝 (start S), c/2 ≤ offset N H p (Y.1 x)-offset N H p (Y.1 y) := by
  have f : Continuous (fun Y : Layout S => offset N H p (Y.1 x)-offset N H p (Y.1 y)) := by
    unfold offset
    fun_prop
  exact ((f.continuousAt (x:=start S)).eventually_const_lt ((half_lt_self pc).trans_le g)).mono
    fun _ e => e.le

theorem role {α : Type} {f : α → S.label}
    (b : Tracking N (S.L ∘ f) e p H K ξ (Icc l u))
    (ok : ∀ i, Track N e p H K ξ l u (S.L i) → Track N e p H (2*K) (2*ξ) l u (Y.1 i))
    (g : Good Y safe) (inj : Function.Injective f) :
    Mixed.Family N (Y.1 ∘ f) e p H (2*K) (2*ξ) (Icc l u) := by
  have h (i) := ok (f i) ⟨b.size i,fun t ht => b.param t ht i⟩
  exact ⟨b.unit,b.hor,fun i => (h i).1,fun t ht i => (h i).2 t ht,
    fun _ _ n X => g.skew.feet (inj.ne n) X⟩

end Parabolic

end
end Voronoi.Exposure
