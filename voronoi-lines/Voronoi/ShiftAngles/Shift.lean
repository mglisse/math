import Voronoi.ShiftAngles.Block
import Voronoi.LocalFrames.Choice

/-!
# Changing origin for layout variables and strict tests
-/

namespace Voronoi.ShiftAngles

open Finset Exponent Exponent.Count Exponent.Nearest Angular AngularScale Exposure Sectors
open scoped Classical
noncomputable section

variable {d n q m b : ℕ} {S : Sample R3 (some d)}
variable {i j k x y z u v a : S.label} {r s : Fin (S.k+2)} {V : Finset S.label}
variable {Y : Layout S} {safe : Safety S} {F : S.label → S.label → Prop}
variable {L : S.label → Site R3} {p : Polar.Parameters R3 q}
variable {f : Frame R3} {O P : R3} {o : Bool}
open Ribbon (Edges Rows)

open Filter
open scoped Topology

abbrev here (S : Sample R3 (some d)) (O : R3) := S.inUnits O one_pos

def shift (Y : Layout S) (O : R3) : Layout (here S O) :=
  (fun i => (Y.1 i).inUnits O 1, fun e => Site.moved O 1 (Y.2 e))

theorem shift_start (S : Sample R3 (some d)) (O : R3) :
    shift (start S) O = start (here S O) := rfl

theorem shift_cont (S : Sample R3 (some d)) (O : R3) :
    Continuous (fun Y : Layout S => shift Y O) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun e => ?_)
  · refine Site.continuous_site ?_ ?_ <;>
      simp only [Site.inUnits,Site.foot,Site.station,Site.atStation] <;> fun_prop
  · unfold Site.moved
    fun_prop

theorem shift_event {P : Layout (here S O) → Prop}
    (h : ∀ᶠ Y in 𝓝 (start (here S O)), P Y) :
    ∀ᶠ Y in 𝓝 (start S), P (shift Y O) :=
  ((shift_cont S O).continuousAt (x:=start S)).eventually h

theorem shift_pair {W : Finset S.label} (good : Good Y safe)
    (t : Available S W i j V) (O : R3) :
    Exposure.Pair (shift Y O).1 i j V ((shift Y O).2 (W,i,j,V)) := by
  have g := good.pair t
  constructor
  · rw [← sub_eq_zero]
    simp only [shift,Site.inUnits_gap,g.tie,sub_self,zero_div]
  intro l m a b
  rw [← sub_pos]
  simp only [shift,Site.inUnits_gap,one_pow,div_one,sub_pos]
  exact g.strict _ m a b

def radius (Y : Layout S) (O : R3) (i : S.label) := ‖((shift Y O).1 i).p‖

theorem radius_start (S : Sample R3 (some d)) (O : R3) (i : S.label) :
    radius (start S) O i = dist ((S.L i).foot O) O := by
  simp only [radius,start,shift,Site.inUnits,inv_one,one_smul,dist_eq_norm]

theorem radius_cont (S : Sample R3 (some d)) (O : R3) (i : S.label) :
    Continuous (fun Y : Layout S => radius Y O i) :=
  (Site.continuous_p.comp ((continuous_apply i).comp (shift_cont S O).fst)).norm

theorem ratio (h : radius (start S) O i < 4*radius (start S) O j) :
    ∀ᶠ Y in 𝓝 (start S), radius Y O i ≤ 4*radius Y O j :=
  ((radius_cont S O i).continuousAt.eventually_lt
    (continuousAt_const.mul (radius_cont S O j).continuousAt) h).mono fun _ e => e.le

end
end Voronoi.ShiftAngles
