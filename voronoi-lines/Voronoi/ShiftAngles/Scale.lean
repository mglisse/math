import Voronoi.ShiftAngles.Steps

/-!
# Excluding the three measured edges after a simultaneous perturbation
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
variable {row : Rows S F b} {core : Edges S F → Finset S.label}
variable {w : S.label → Bool}
open LocalFrames (need labels)

variable {row : Rows S F (need p d+1)} {g : Patch S p O core row w}

theorem Held.scene (u : Held g Y) (good : Good Y safe)
    (size : (labels S F).card ≤ 9*q+6) (roles : RoleGraph S F r s)
    (meas : Orders S core row (chooseDir Y.1 w) a x y z) :
    ∃ t H X, 0 < t ∧ Regular g Y t ∧
      Scene F g.f (axesAt Y O w) p.ε p.K (theta g t) H X := by
  letI : Nonempty S.label := ⟨x⟩
  obtain ⟨v,keep⟩ := g.clean size
  let left := fun i => S.color i = r
  have sub ⦃i j⦄ (e : edge (either F) left (labels S F) i j) : F i j :=
    roles.direct e.2.2.1 e.2.2.2
  have up (k) (reg : Regular g Y (v k)) (i j) (e : edge (either F) left (labels S F) i j) :
      statistic g.f (axesAt Y O w) (theta g (v k)) i ≤
      statistic g.f (axesAt Y O w) (theta g (v k)) j := by
    let l : Edges S F := ⟨(i,j),sub e⟩
    exact ((u.stations good (keep k).1 reg (fst (sub e)) (snd (sub e))
      (hit g (v k) l).ne l).mp (meas.forward _ l)).le
  obtain ⟨k,reg,ok⟩ := RaySigns.selected (f:=g.f) (F:=either F) (left:=left)
    p.d size (g.seq.spans v) le_rfl (axesAt Y O w) p.tune.pos up
    (fun k _ m => u.small (keep k).1 (LocalFrames.mem.mp m))
    (fun k _ _ e => u.point good roles _ (keep k).2 (sub e))
  have inj := ok.injective p.tune.pos p.tiny
    (fun i j ne => (good.skew.inUnits O one_pos).different ne (same Y O w i) (same Y O w j))
  obtain ⟨H,X,h⟩ := extract p.tune ok roles.simple inj (D:=F) (fun _ _ e =>
    ⟨LocalFrames.mem.mpr (fst e),LocalFrames.mem.mpr (snd e),.inl e,(roles.color e).1⟩)
  exact ⟨v k,H,X,(keep k).1,reg,h⟩

theorem Held.exclude (u : Held g Y) (good : Good Y safe)
    (sc : Scale p.ε p.K) (size : (labels S F).card ≤ 9*q+6) (roles : RoleGraph S F r s)
    (lo : radius Y O x ≤ 4*radius Y O y) (hi : radius Y O y ≤ 4*radius Y O x)
    (meas : Orders S core row (chooseDir Y.1 w) a x y z) : False := by
  obtain ⟨t,H,X,z₀,reg,h⟩ := u.scene good size roles meas
  obtain ⟨e,ac⟩ := meas.earlier t
  obtain ⟨l,bd⟩ := meas.later t
  refine block h sc meas.ay meas.xy meas.xz
    ((u.stations good z₀ reg (fst meas.ay) (fst meas.xy) meas.ax e).mp ac)
    ((u.stations good z₀ reg (snd meas.xy) (snd meas.xz) meas.yz l).mp bd) ?_ ?_ <;>
    rw [(same Y O w x).1,(same Y O w y).1]
  · exact lo
  exact hi

end
end Voronoi.ShiftAngles
