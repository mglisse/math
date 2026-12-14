import Voronoi.Exposure.SideBox

/-!
# Slack in the original estimates at any prospective root
-/

namespace Voronoi.Exposure

open Finset Set Filter Exponent Exponent.Nearest Exponent.Count Exponent.Height Exponent.NearFoot
open scoped Classical Topology
noncomputable section

namespace Slice

variable {α θ η κ ζ δ ρ ξ D t ω τ ε K : ℝ} {d q n b l m H : ℕ}
variable {N X O P Q : R3} {f : Frame R3}

variable {S : Sample R3 (some d)} {u : Node S N} {G : TestGraph S q} {A : Annuli n κ}
variable {o W : Finset S.label} {Y : Layout S} {safe : Safety S}
variable {a : Batch G u A D (ρ/100) (ζ/100)}
variable {i : G.I} {j : G.J} {k l : Fin n} {e : G.edge}

def query (a : Batch G u A D (ρ/100) (ζ/100)) (Y : Layout S) (k : Fin n) (e : G.edge) :=
  point Y G (a.pick k e) e

@[fun_prop] theorem query_cont (a : Batch G u A D (ρ/100) (ζ/100)) (k : Fin n) (e : G.edge) :
    Continuous (fun Y : Layout S => query a Y k e) := by
  unfold query point
  fun_prop

theorem radius_pos (a : Batch G u A D (ρ/100) (ζ/100)) (k : Fin n) (e : G.edge) :
    0 < u.radius (a.pick k e) := (A.lo_pos k).trans_le (a.dist k e).1

theorem slack (a : Batch G u A D (ρ/100) (ζ/100)) (k : Fin n) (i : G.I)
    (p : Prepared S N α θ o) (tiny : θ ≤ 1/100000) :
    ‖(G.A i).foot (S.X (a.pick k a.base))‖ < 6*(ρ*D) ∧
    |z N ((G.A i).foot (S.X (a.pick k a.base)))| < ρ*D^2 := by
  let Q := (G.A i).foot (S.X (a.pick k a.base))
  have g : ‖h N Q‖ ≤ 40*(ρ/100)*D ∧ |z N Q| ≤ 40*(ρ/100)*D^2 :=
    a.small_at p (a.window p (a.later k a.base)) i
  have pr : 0 < ρ := by linarith only [a.pos]
  have v := mul_pos pr a.pd
  have t := mul_pos pr (sq_pos_of_pos a.pd)
  have size := (a.scale_min (G.m a.base)).trans (a.tiny_scale p tiny _)
  have e : ‖Q‖ ≤ ‖h N Q‖ + |z N Q| := by
    have d := norm_add_le (h N Q) ((z N Q) • N)
    rwa [Height.split,norm_smul,Real.norm_eq_abs,p.unit,mul_one] at d
  change ‖Q‖ < 6*(ρ*D) ∧ |z N Q| < ρ*D^2
  constructor
  · linarith only [e,g.1,g.2,v,mul_le_mul_of_nonneg_left size v.le]
  · linarith only [g.2,t]

theorem near_small (a : Batch G u A D (ρ/100) (ζ/100)) (k : Fin n) (i : G.I)
    (p : Prepared S N α θ o) (tiny : θ ≤ 1/100000) :
    ∀ᶠ Y in 𝓝 (start S), Small N D ρ (Y.1 (G.i i)) (query a Y k a.base) := by
  have g := slack a k i p tiny
  have tilt : |z N (G.A i).u| ≤ ρ/100*D :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans ((u.ord _).trans (a.left i))
  have t : |z N (G.A i).u| < ρ*D := by linarith only [tilt,mul_pos a.pos a.pd]
  have c : Continuous (fun Y : Layout S => (Y.1 (G.i i)).foot (query a Y k a.base)) := by
    unfold Site.foot Site.atStation Site.station
    fun_prop
  have v : Continuous (fun Y : Layout S => |z N (Y.1 (G.i i)).u|) := by fun_prop
  have l := c.continuousAt (x:=start S)
  have u := v.continuousAt (x:=start S)
  have b := (z N).continuous.continuousAt.comp l
  filter_upwards [u.eventually_lt_const t,l.norm.eventually_lt_const g.1,
    b.abs.eventually_lt_const g.2] with Y e f h
  exact ⟨e.le,f.le,h.le⟩

theorem near_large (a : Batch G u A D (ρ/100) (ζ/100)) (k : Fin n) (j : G.J)
    (p : Prepared S N α θ o) :
    ∀ᶠ Y in 𝓝 (start S), Large N (a.scale j) ρ (Y.1 (G.j j)) (query a Y k a.base) (a.ref j) := by
  have b := a.large_at p (a.window p (a.later k a.base)) j
  have r : 0 < ρ := by linarith only [a.pos]
  have s := a.scale_pos j
  have t : |z N (G.B j).u| < 2*a.scale j := by linarith only [a.cost_large j,s]
  have c : Continuous (fun Y : Layout S => (Y.1 (G.j j)).foot (query a Y k a.base)) := by
    unfold Site.foot Site.atStation Site.station
    fun_prop
  have v : Continuous (fun Y : Layout S => |z N (Y.1 (G.j j)).u|) := by fun_prop
  have l := c.continuousAt (x:=start S)
  have u := v.continuousAt (x:=start S)
  have g := ((h N).continuous.continuousAt.comp l).sub (continuousAt_const (y:=h N (a.ref j)))
  have f := ((z N).continuous.continuousAt.comp l).sub (continuousAt_const (y:=z N (a.ref j)))
  have u1 : 4*(ρ/100)*a.scale j < ρ*a.scale j := by linarith only [mul_pos r s]
  have u2 : 4*(ρ/100)*a.scale j^2 < ρ*a.scale j^2 := by
    linarith only [mul_pos r (sq_pos_of_pos s)]
  filter_upwards [u.eventually_lt_const t,g.norm.eventually_lt_const (b.1.trans_lt u1),
    f.abs.eventually_lt_const (b.2.trans_lt u2)] with Y e l h
  exact ⟨e.le,l.le,h.le⟩

end Slice

end
end Voronoi.Exposure
