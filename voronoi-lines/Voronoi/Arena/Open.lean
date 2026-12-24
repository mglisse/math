import Voronoi.Arena.Sight

/-!
# Stability of the strict offset test
-/

namespace Voronoi.Arena

open Finset Exponent Exponent.Nearest Departure
open scoped Classical
noncomputable section

variable {f : Frame R3} {A B t r s δ K M α θ : ℝ} {O X Y N P Q : R3}
variable {ι : Type} {L L' : ι → Site R3} {a b c d i j : ι}
variable {I V : Finset ι} {u v w : Site R3}
variable {n m k h : ℕ} {l z : Fin n → ℝ} {e : Fin m ↪o Fin n} {p q : Fin n}

open Filter
open scoped Topology
variable {γ : Type} [TopologicalSpace γ] {x : γ} {y : γ → R3} {b₀ : γ → Site R3}

theorem Ray.nearby (v₀ : Ray f A B O (y x)) (h : Continuous y) :
    ∀ᶠ u in 𝓝 x, Ray f A B O (y u) := by
  have p : ContinuousAt (fun u => depth f O (y u)) x := by unfold depth; fun_prop
  have q : ContinuousAt (fun u => side f O (y u)) x := by unfold side; fun_prop
  have a : ContinuousAt (fun u => |inner ℝ (y u-O) f.e|) x := by fun_prop
  filter_upwards [continuousAt_const.eventually_lt p v₀.pos,
    (continuousAt_const.mul p).eventually_lt q v₀.lo,
    q.eventually_lt (continuousAt_const.mul p) v₀.hi,a.eventually_lt q v₀.axial]
    with _ z r s t
  exact ⟨z,r,s,t⟩

theorem Fits.nearby (v₀ : Fits f O (y x) (b₀ x)) (h : Continuous y) (m : Continuous b₀) :
    ∀ᶠ u in 𝓝 x, Fits f O (y u) (b₀ u) := by
  have p : ContinuousAt (fun u => ‖(b₀ u).foot O-O‖) x := by
    unfold Site.foot Site.atStation Site.station
    fun_prop
  have q : ContinuousAt (fun u => limit f O (y u)) x := by unfold limit side; fun_prop
  exact p.eventually_lt q v₀

theorem View.nearby {L : γ → ι → Site R3}
    (v₀ : View f A B O (y x) (L x a) (L x b) (L x c))
    (h : Continuous y) (m : Continuous L) :
    ∀ᶠ u in 𝓝 x, View f A B O (y u) (L u a) (L u b) (L u c) := by
  have q (i) : Continuous (fun t => L t i) := (continuous_apply i).comp m
  filter_upwards [v₀.ray.nearby (y:=y) h,v₀.first.nearby (y:=y) (b₀:=fun t => L t a) h (q a),v₀.second.nearby (y:=y) (b₀:=fun t => L t b) h (q b),
    v₀.middle.nearby (y:=y) (b₀:=fun t => L t c) h (q c)] with _ w x y z
  exact ⟨w,x,y,z⟩

end
end Voronoi.Arena
