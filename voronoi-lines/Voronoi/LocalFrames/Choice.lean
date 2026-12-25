import Voronoi.LocalFrames.Order

/-!
# One successful scale for all the labels at once
-/

namespace Voronoi.LocalFrames

open Finset Exponent Exponent.Count Exponent.Nearest Angular AngularScale Exposure Sectors
open scoped Classical
noncomputable section

variable {d n q m b : ℕ} {S : Sample R3 (some d)}
variable {i j k x y z u v a : S.label} {r s : Fin (S.k+2)} {V : Finset S.label}
variable {Y : Layout S} {safe : Safety S} {F : S.label → S.label → Prop}
variable {L : S.label → Site R3} {p : Polar.Parameters R3 q}
variable {W : Finset (S.label × S.label)} {o : Bool}
open Ribbon (Edges Rows)
variable {row : Rows S F n} {g : Prepared Y p row b o}

theorem scale (g : Prepared Y p row (need p d+1) o)
    (size : (labels S F).card ≤ 9*q+6) (roles : RoleGraph S F r s)
    (good : Good Y safe) (meas : Measures S row W (directed Y.1 o)) :
    ∃ t, 0 < t ∧ Regular g t ∧
      Chosen (either F) (fun i => S.color i = r) (labels S F) g.f (directed Y.1 o)
        (theta g t) p.d.factor p.ε := by
  obtain ⟨u,keep⟩ := clean g size
  have spans := g.seq.spans u
  let left := fun i => S.color i = r
  have sub ⦃i j⦄ (e : edge (either F) left (labels S F) i j) : F i j :=
    roles.direct e.2.2.1 e.2.2.2
  obtain ⟨k,reg,hit⟩ := RaySigns.selected (f:=g.f) (F:=either F) (left:=left)
    p.d size spans le_rfl (directed Y.1 o) p.tune.pos
    (fun k a _ _ e => (Regular.order (g:=g) (t:=u k) a (keep k).1 good meas (sub e)).le)
    (fun k _ m => small g (keep k).1 (mem.mp m))
    (fun k _ _ e => point g good roles _ (keep k).2 (sub e))
  exact ⟨u k,(keep k).1,reg,hit⟩

theorem scene [Nonempty S.label] (g : Prepared Y p row (need p d+1) o)
    (size : (labels S F).card ≤ 9*q+6) (roles : RoleGraph S F r s)
    (good : Good Y safe) (meas : Measures S row W (directed Y.1 o)) :
    ∃ t H X, 0 < t ∧ Regular g t ∧
      Scene F g.f (directed Y.1 o) p.ε p.K (theta g t) H X := by
  obtain ⟨t,z,w,ok⟩ := scale g size roles good meas
  have inj := ok.injective p.tune.pos p.tiny
    (fun _ _ ne => good.skew.different ne (Sectors.same _ _ _) (Sectors.same _ _ _))
  obtain ⟨H,X,u⟩ := extract p.tune ok roles.simple inj (D:=F) (fun _ _ e =>
    ⟨mem.mpr (fst e),mem.mpr (snd e),.inl e,(roles.color e).1⟩)
  exact ⟨t,H,X,z,w,u⟩

end
end Voronoi.LocalFrames
