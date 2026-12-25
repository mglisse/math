import Voronoi.ShiftAngles.Patch

/-!
# The discarded steps at a common shifted origin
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

variable {g : Patch S p O core row w}

def band (g : Patch S p O core row w) (t : Fin b) (i : Finset S.label) :=
  Polar.β (here S O) g.f.N i ∈ Set.Icc (g.A t) (g.C t)

theorem Patch.distinct {t u : Fin b} {i : Finset S.label}
    (a : band g t i) (c : band g u i) : t = u := by
  have cmp (t u : Fin b) (v : band g t i) (w : band g u i) : ¬ t < u := by
    intro e
    unfold band at v w
    linarith only [v.2,w.1,g.seq.sep e,mul_le_mul_of_nonneg_right p.large
      (g.seq.positive t).le,g.seq.positive t]
  exact le_antisymm (not_lt.mp (cmp u t c a)) (not_lt.mp (cmp t u a c))

theorem Patch.clean {row : Rows S F (need p d+1)} (g : Patch S p O core row w)
    (size : (labels S F).card ≤ 9*q+6) :
    ∃ t : Fin p.d.count ↪o Fin (need p d+1), ∀ k, 0 < t k ∧
      Clear S (labels S F) (band g (t k)) := by
  let v : Fin (need p d) ↪o Fin (need p d+1) :=
    OrderEmbedding.ofStrictMono Fin.succ (fun _ _ h => Fin.succ_lt_succ_iff.mpr h)
  let B i := band g (v i)
  have apart : ∀ ⦃i j W⦄, B i W → B j W → i = j :=
    fun _ _ _ a c => v.injective (Patch.distinct (g:=g) a c)
  obtain ⟨u,keep⟩ := suborder (clear apart size) (m:=p.d.count) le_rfl
  exact ⟨u.trans v,fun k => ⟨Fin.succ_pos _,keep k⟩⟩

theorem hit (g : Patch S p O core row w) (t : Fin b) (e : Edges S F) :
    S.Hit (row t e) e.val.1 e.val.2 :=
  let v := (g.sees t e).sees.hit
  ⟨v.mem,v.left,v.right,v.ne⟩

theorem Held.point (u : Held g Y) (good : Good Y safe) (roles : RoleGraph S F r s)
    (t : Fin b) (clean : Clear S (labels S F) (band g t)) (e : F i j) :
    ∃ h ∈ Set.Icc (g.A t/2) (p.L*g.C t), ∃ R t',
      Point g.f (labels S F) (axesAt Y O w) i j p.ε h R t' := by
  let a : Edges S F := ⟨(i,j),e⟩
  have v := g.sees t a
  have avail := clean _ (Set.Ioo_subset_Icc_self v.range) _ _ (hit g t a)
    (LocalFrames.mem.mpr (fst e)) (LocalFrames.mem.mpr (snd e))
    (fun _ m => roles.roles e (LocalFrames.mem.mp m))
  have ok := shift_pair good avail O
  exact (u.kept t a (labels S F)).point (same Y O w) ok.tie ok.strict

end
end Voronoi.ShiftAngles
