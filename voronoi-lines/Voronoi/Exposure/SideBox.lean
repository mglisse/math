import Voronoi.Exposure.Graph
import Voronoi.Exposure.Rows
import Voronoi.Exponent.SideRule

/-!
# Transferring the original slope references to a strict test
-/

namespace Voronoi.Exposure

open Finset Set Filter Exponent Exponent.Nearest Exponent.Count Exponent.Height Exponent.NearFoot
open scoped Classical Topology
noncomputable section

namespace Slice

variable {α θ η κ ζ δ ρ ξ D t ω τ ε K : ℝ} {d q n b l m H : ℕ}
variable {N X O P Q : R3} {f : Frame R3}

/-- A small change of the sites and of the root. The reference
on the larger side stays at its original value. -/
structure Small (N : R3) (D ρ : ℝ) (i : Site R3) (X : R3) : Prop where
  tilt : |z N i.u| ≤ ρ*D
  near : ‖i.foot X‖ ≤ 6*(ρ*D)
  low : |z N (i.foot X)| ≤ ρ*D^2

structure Large (N : R3) (D ρ : ℝ) (j : Site R3) (X Q : R3) : Prop where
  tilt : |z N j.u| ≤ 2*D
  hor : ‖h N (j.foot X)-h N Q‖ ≤ ρ*D
  ver : |z N (j.foot X)-z N Q| ≤ ρ*D^2

def InBox (N O P : R3) (D ρ : ℝ) (X : R3) :=
  ‖h N X-O‖ ≤ ρ*D ∧ |z N X-z N P| ≤ ρ

theorem diff (r : InBox N O P D ρ X) (p : ‖h N P-O‖ ≤ ρ*D) :
    ‖h N (X-P)‖ ≤ 2*ρ*D ∧ |z N (X-P)| ≤ ρ := by
  rw [map_sub,map_sub,← sub_sub_sub_cancel_right _ _ O]
  exact ⟨(norm_sub_le _ _).trans (by linarith only [r.1,p]),r.2⟩

theorem Small.control {i : Site R3} (a : Small N D ρ i P)
    (unit : ‖N‖ = 1) (p : 0 < ρ) (tiny : ρ ≤ 1) (pd : 0 < D)
    (u : InBox N O P D ρ X) (v : ‖h N P-O‖ ≤ ρ*D) :
    ‖h N (i.foot X)‖ ≤ 40*ρ*D ∧ |z N (i.foot X)| ≤ 40*ρ*D^2 := by
  obtain ⟨dx,dz⟩ := diff u v
  obtain ⟨b,c⟩ := Height.shift unit (a.tilt.trans (mul_le_of_le_one_left pd.le tiny))
    dx (dz.trans (by linarith))
  have r := norm_le_norm_sub_add (z N (i.foot X)) (z N (i.foot P))
  simp only [Real.norm_eq_abs] at r
  refine ⟨(norm_le_norm_sub_add _ (h N (i.foot P))).trans ?_,r.trans ?_⟩
  · have l := (h_bound unit _).trans a.near
    linarith only [l,b,mul_pos p pd]
  · linarith only [c,a.low,mul_pos p (sq_pos_of_pos pd)]

theorem Large.control {j : Site R3} (a : Large N K ρ j P Q)
    (unit : ‖N‖ = 1) (p : 0 < ρ) (pd : 0 < D) (size : D ≤ K)
    (u : InBox N O P D ρ X) (v : ‖h N P-O‖ ≤ ρ*D) :
    ‖h N (j.foot X)-h N Q‖ ≤ 2*(40*ρ)*K ∧ |z N (j.foot X)-z N Q| ≤ 2*(40*ρ)*K^2 := by
  obtain ⟨dx,dz⟩ := diff u v
  have cmp : ‖h N (X-P)‖ ≤ ρ*(2*K) := dx.trans (by
    linarith only [mul_le_mul_of_nonneg_left size p.le])
  obtain ⟨b,c⟩ := Height.shift unit a.tilt cmp dz
  have pk := pd.trans_le size
  refine ⟨(norm_sub_le_norm_sub_add_norm_sub _ (h N (j.foot P)) _).trans ?_,
    (abs_sub_le _ (z N (j.foot P)) _).trans ?_⟩
  · linarith only [b,a.hor,mul_pos p pk]
  · linarith only [c,a.ver,mul_pos p (sq_pos_of_pos pk)]

variable {S : Sample R3 (some d)} {u : Node S N} {G : TestGraph S q} {A : Annuli n κ}
variable {o W : Finset S.label} {Y : Layout S} {safe : Safety S}
variable {a : Batch G u A D (ρ/100) (ζ/100)}

theorem pressure (p : Prepared S N α θ o) (tiny : ρ ≤ 1/1000000000000000)
    (w : ‖h N P-u.O‖ ≤ ρ*D) (i : G.I) (j : G.J)
    (small : Small N D ρ (Y.1 (G.i i)) P)
    (large : Large N (a.scale j) ρ (Y.1 (G.j j)) P (a.ref j)) {Z : R3}
    (x : InBox N u.O P D ρ X) (y : InBox N u.O P D ρ Z) :
    Approx N ((Y.1 (G.j j)).foot X-(Y.1 (G.i i)).foot Z) (a.L j)
      ((3*(40*ρ)*(1+6/(1/400)))/((1/400)*a.scale j)) := by
  have b := a.scale_pos j
  have r : 0 < ρ := by linarith only [a.pos]
  have u := small.control p.unit r (by linarith only [tiny]) a.pd y w
  have v := large.control p.unit r a.pd (a.scale_min j) x w
  refine approximate_chord b (by norm_num : (0:ℝ) < 1/400) (by positivity : 0 ≤ 40*ρ)
    (by linarith only [tiny]) ?_ ((h_bound p.unit _).trans (a.upper p j).1) v.1 v.2 ?_ ?_
  · linarith only [a.altitude p j]
  · exact u.1.trans (mul_le_mul_of_nonneg_left (a.scale_min j) (by positivity))
  · exact u.2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ a.pd.le (a.scale_min j) 2) (by positivity))

end Slice

end
end Voronoi.Exposure
