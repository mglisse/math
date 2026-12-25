import Voronoi.LocalFrames.Small

/-!
# Discarding failed test points while reserving the first step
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

def band (g : Prepared Y p row b o) (t : Fin b) (i : Finset S.label) :=
  Polar.β S g.f.N i ∈ Set.Icc (g.A t) (g.C t)

theorem clean (g : Prepared Y p row (need p d+1) o)
    (size : (labels S F).card ≤ 9*q+6) :
    ∃ t : Fin p.d.count ↪o Fin (need p d+1), ∀ k, 0 < t k ∧
      Clear S (labels S F) (band g (t k)) := by
  let v : Fin (need p d) ↪o Fin (need p d+1) :=
    OrderEmbedding.ofStrictMono Fin.succ (fun _ _ h => Fin.succ_lt_succ_iff.mpr h)
  let B i := band g (v i)
  have apart : ∀ ⦃i j w⦄, B i w → B j w → i = j :=
    fun _ _ _ a c => v.injective (distinct (g:=g) a c)
  obtain ⟨u,keep⟩ := suborder (clear apart size) (m:=p.d.count) le_rfl
  exact ⟨u.trans v,fun k => ⟨Fin.succ_pos _,keep k⟩⟩

theorem point (g : Prepared Y p row b o)
    (good : Good Y safe) (roles : RoleGraph S F r s) (t : Fin b)
    (clean : Clear S (labels S F) (band g t)) (e : F i j) :
    ∃ u ∈ Set.Icc (g.A t/2) (p.L*g.C t), ∃ R w,
      Point g.f (labels S F) (directed Y.1 o) i j p.ε u R w := by
  let a : Edges S F := ⟨(i,j),e⟩
  have v := g.sees t a
  have w := clean _ (Set.Ioo_subset_Icc_self v.range) _ _ v.sees.hit
    (mem.mpr (fst e)) (mem.mpr (snd e)) (fun _ m => roles.roles e (mem.mp m))
  exact (g.kept t a (labels S F)).point (Sectors.same _ _) (good.pair w).tie (good.pair w).strict

end
end Voronoi.LocalFrames
