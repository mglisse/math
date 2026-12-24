import Voronoi.CylinderTest.Mesh

/-!
# A common letter for every perturbation of one observation
-/

namespace Voronoi.CylinderTest

open Finset Exponent Exponent.Nearest Departure Reach Cylinder
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f g : Frame R3} {L L' : ι → Site R3} {C : Gauge}
variable {n m q l D : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {r S A B ε θ : ℝ} {X Y O Q N T : R3}

open Filter Height
open scoped Topology

/-- Each observation has a transverse direction before perturbation.
Choose its frame now, so all future tests use the same letter. -/
theorem stable (P : Net C) (axes : Fin P.m → Frame R3)
    (good : ∀ T : R3, ‖T‖ = 1 → inner ℝ N T = 0 →
      (axes (P.code T)).N = N ∧ ‖T-(axes (P.code T)).T‖ < C.ε)
    (unit : ‖N‖ = 1) (pa : 0 < A) (high : 4*B ≤ C.ε)
    (w : Sphere ∅ L O N S i j (C.ε/64) X r θ) (m : θ ∈ Set.Icc A B) :
    ∃ b, ∀ᶠ z : (ι → Site R3) × R3 in 𝓝 (L,X), ∀ U,
      Exposure.Pair z.1 i j U z.2 →
        Code U z.1 O (axes b) (2*(2*S)) i j C.ε (A/2/4) (2*(2*B)) := by
  let R (z : (ι → Site R3) × R3) := (z.1 i).residual z.2
  let J := (L,X)
  have size := Cylinder.measure unit w.pos (pa.trans_le m.1)
    (by linarith only [m.2,high,C.tiny]) w.length
    ((Site.normal_offset _ _ _ w.pos).trans (congrArg (fun t => r*t) w.turn))
  have pos : 0 < ‖h N (R J)‖ := by
    change 0 < ‖h N ((L i).residual X)‖
    linarith only [size.2.1,mul_pos w.pos (pa.trans_le m.1)]
  let T := Polar.ray N (R J)
  obtain ⟨axis,near⟩ := good T (Frame.dir_unit pos) (Polar.perpendicular unit _)
  have ct : Continuous (fun z : (ι → Site R3) × R3 => (z.1 i).foot z.2) := by
    unfold Site.foot Site.atStation Site.station
    fun_prop
  have cr : ContinuousAt (fun z => h N (R z)) J :=
    ((h N).continuous.comp (continuous_snd.sub ct)).continuousAt
  have ray : ContinuousAt (fun z => Polar.ray N (R z)) J :=
    (cr.norm.inv₀ pos.ne').smul cr
  refine ⟨P.code T,?_⟩
  rw [show C.ε/64 = C.ε/16/4 by ring] at w
  filter_upwards [w.nearby m (by linarith only [C.pos]) pa,
    (ray.sub continuousAt_const).norm.eventually_lt_const near] with z u y U p
  obtain ⟨s,t,v,l⟩ := u U p.tie.symm p.strict
  obtain ⟨a,b⟩ := v.step l unit (half_pos pa) (by linarith only [high])
  exact ⟨z.2,(z.1 i).foot z.2,by rw [axis]; exact ⟨a,b,y⟩⟩

end
end Voronoi.CylinderTest
