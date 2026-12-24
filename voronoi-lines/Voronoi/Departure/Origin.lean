import Voronoi.Departure.Coordinates

/-!
# An angular witness at an origin close to one endpoint
-/

namespace Voronoi.Departure

open Finset Exponent Axial Reach
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j l y z : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f : Frame R3} {L : ι → Site R3} {Z : ι → R3} {G F : ι → ι → Prop}
variable {n m q k p D : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {P Q : Fin n → Prop} {s t x r w A H K ε δ : ℝ} {X Y O : R3}

open Book
variable {B : Book ι n} {u v o : Fin n} {U : ι → ι → ℝ}

namespace Book

def shifted (B : Book ι n) (O : R3) (i : ι) := (B.L i).inUnits O 1

theorem off (i : Site R3) (O X : R3) : ‖(i.inUnits O 1).p‖ ≤ ‖i.foot X-O‖ := by
  simp only [Site.inUnits,inv_one,one_smul]
  rw [norm_sub_rev,norm_sub_rev (i.foot X)]
  exact le_of_sq_le_sq (i.closest O (i.station X)) (norm_nonneg _)

theorem Valid.anchor (g : B.Valid) (mi : i ∈ B.V) (O : R3) :
    ‖(B.shifted O i).p‖ ≤ ‖O-B.Z i‖ := by
  have v := off (B.L i) O (B.Z i)
  rwa [g.base mi,norm_sub_rev] at v

/-- Only the intervening loser needs to be near this origin. -/
theorem Visit.point (v : B.Visit u i j) (g : B.Valid)
    (mi : i ∈ B.V) (mj : j ∈ B.V) (ma : a ∈ B.V) (mb : b ∈ B.V)
    (ai : B.route.label a ≠ B.route.label i) (aj : B.route.label a ≠ B.route.label j)
    (bi : B.route.label b ≠ B.route.label i) (bj : B.route.label b ≠ B.route.label j)
    (near : ‖O-B.Z i‖ ≤ 3*B.width u i j)
    (other : ‖(B.shifted O a).p‖ ≤ B.width u i j) :
    ∃ t ∈ B.range u, ∃ r x,
      Hit B.f (B.shifted O i) (B.shifted O j) (B.shifted O a) (B.shifted O b)
        B.η (1000*tolerance) t r x := by
  obtain ⟨_,_,_,h⟩ := v.left
  obtain ⟨t,mt,r,x,e,p,narrow,w⟩ := h.coords g mi near
  let X := B.X u i j
  have cmp (a : ι) : Angular.slice B.f (B.shifted O a) r t x -
      Angular.slice B.f (B.shifted O i) r t x = (B.L a).score X - (B.L i).score X := by
    rw [Angular.slice,Angular.slice,← e]
    exact score_sub _ _ _ _
  refine ⟨t,mt,r,x,p,narrow,?_,?_,other.trans (by linarith only [w,v.pos]),
    sub_eq_zero.mp ((cmp j).trans (sub_eq_zero.mpr v.tie)),?_,?_⟩
  · exact (g.anchor mi O).trans (by linarith only [w,near,v.pos])
  · apply (g.anchor mj O).trans
    have d := v.size
    rw [len,dist_eq_norm] at d
    linarith only [w,near,v.pos,d,norm_sub_le_norm_sub_add_norm_sub O (B.Z i) (B.Z j)]
  · rw [← sub_neg,cmp]
    exact sub_neg.mpr (v.strict ma ai aj)
  · rw [← sub_neg,cmp]
    exact sub_neg.mpr (v.strict mb bi bj)

end Book

end
end Voronoi.Departure
