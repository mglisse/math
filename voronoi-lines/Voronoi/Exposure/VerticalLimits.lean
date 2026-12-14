import Voronoi.Exposure.Outer
import Voronoi.Log.VerticalBand

/-!
# Transferring the height constraints without a strict last block
-/

namespace Voronoi.Exposure

open Finset Exponent Exponent.Nearest Set Filter
open scoped Classical Topology
noncomputable section

open Count Log Log.Panel
variable {d q n b m D k : ℕ} {S : Sample R3 (some d)} {G : TestGraph S q}
variable {Y : Layout S} {safe : Safety S} {W V : Finset S.label} {i j : S.label}
variable {δ ξ K H M R : ℝ} {N X O P Q T : R3} {L U : Fin n → ℝ}
open Exponent.Height Exponent.Tall Metric
namespace High
variable {x y : S.label} {B : Series S (S.Z N) (n+2) (M*R)}

theorem data (h : 0 < H) (p : 0 < K) (i j : S.label)
    (w : Data N (S.L j) (z N (S.L i).p) H K) :
    ∀ᶠ Y in 𝓝 (start S), Data N (Y.1 j) (z N (Y.1 i).p) H (2*K) := by
  have a : Continuous (fun Y : Layout S => ‖(Y.1 j).p‖) := by fun_prop
  have b : Continuous (fun Y : Layout S => |z N (Y.1 j).p-z N (Y.1 i).p|) := by fun_prop
  have c : Continuous (fun Y : Layout S => |z N (Y.1 j).u|) := by fun_prop
  have u : K < 2*K := by linarith
  have v : 3*K^2/H < 3*(2*K)^2/H := div_lt_div_of_pos_right
    (by linarith only [sq_pos_of_pos p]) h
  filter_upwards [a.continuousAt.eventually_lt_const (w.bound.trans_lt u),
    b.continuousAt.eventually_lt_const (w.level.trans_lt v),
    c.continuousAt.eventually_lt_const (w.tilt.trans_lt (div_lt_div_of_pos_right u h))]
    with Y s t r
  exact ⟨s.le,t.le,r.le⟩

theorem contact (p : 0 < K) (i : S.label) (Z : Layout S → R3) (c : Continuous Z)
    (l : dist (axis N (Z (start S)) (S.L i)) Q < ξ/2)
    (a : ‖(S.L i).foot (Z (start S))‖ ≤ K)
    (r : 1/8 ≤ ‖rad N (Z (start S)) (S.L i)‖) :
    ∀ᶠ Y in 𝓝 (start S), Contact N (Z Y) (Y.1 i) (closedBall Q (ξ/2)) (2*K) (1/16) := by
  have f : Continuous (fun Y : Layout S => (Y.1 i).foot (Z Y)) := by
    unfold Site.foot Site.atStation Site.station
    fun_prop
  have g : Continuous (fun Y : Layout S => axis N (Z Y) (Y.1 i)) := (h N).continuous.comp f
  have v : Continuous (fun Y : Layout S => rad N (Z Y) (Y.1 i)) :=
    ((h N).continuous.comp c).sub g
  have e := (g.dist (continuous_const (y:=Q))).continuousAt (x:=start S)
  have low : (1:ℝ)/16 < 1/8 := by norm_num
  have high : K < 2*K := by linarith
  filter_upwards [e.eventually_lt_const l,
    (f.norm.continuousAt (x:=start S)).eventually_lt_const (a.trans_lt high),
    (v.norm.continuousAt (x:=start S)).eventually_const_lt (low.trans_le r)] with Y b d w
  exact ⟨mem_closedBall.mpr b.le,d.le,w.le⟩

structure Range (N O Q T : R3) (K ξ δ l u : ℝ) (i j : Site R3) (X : R3) : Prop where
  height : z N X ∈ Icc (l-δ) (u+δ)
  center : h N X ∈ closedBall O (ξ/2)
  bound : ‖h N X‖ ≤ 2*K
  left : Contact N X i (closedBall Q (ξ/2)) (2*K) (1/16)
  right : Contact N X j (closedBall T (ξ/2)) (2*K) (1/16)

theorem limits (p : 0 < δ) (a : Tall.Band S N K) (b : S.Hit W i j)
    (v : S.Z N W ∈ Icc H M)
    (u : dist (S.W N W) O < ξ/2)
    (l : dist (axis N (S.X W) (S.L i)) Q < ξ/2)
    (r : dist (axis N (S.X W) (S.L j)) T < ξ/2)
    (e : 1/8 ≤ ‖rad N (S.X W) (S.L i)‖) (f : 1/8 ≤ ‖rad N (S.X W) (S.L j)‖)
    (V : Finset S.label) :
    ∀ᶠ Y in 𝓝 (start S), Range N O Q T K ξ δ H M (Y.1 i) (Y.1 j) (Y.2 (W,i,j,V)) := by
  let Z := fun Y : Layout S => Y.2 (W,i,j,V)
  have c : Continuous Z := by unfold Z; fun_prop
  have py := zero_lt_one.trans_le a.big
  have d := (h N).continuous.comp c
  have sl : K < 2*K := by linarith only [py]
  have zc : Continuous (fun Y => z N (Z Y)) := (z N).continuous.comp c
  filter_upwards [Outer.near p (zc.continuousAt (x:=start S)) v,
    ((d.dist (continuous_const (y:=O))).continuousAt (x:=start S)).eventually_lt_const u,
    (d.norm.continuousAt (x:=start S)).eventually_lt_const ((a.center b.mem).trans_lt sl),
    contact py i Z c l (a.high _ b.mem _ b.left).bound e,
    contact py j Z c r (a.high _ b.mem _ b.right).bound f] with Y w t n g h
  exact ⟨w,mem_closedBall.mpr t.le,n.le,g,h⟩

end High

end
end Voronoi.Exposure
