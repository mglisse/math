import Voronoi.Exponent.Combine
import Voronoi.Exponent.GroupLink

/-!
# Changing units on the whole sample

After changing origin and length unit, the same sets are exact
winners at the transformed marks. All radii and diameters scale
together. The color and the label order stay fixed.
-/

namespace Voronoi.Exponent

open Finset
open scoped Classical

variable {α E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A r d : ℝ} {S : Finset α} {L : α → Site E} {X : E}

theorem Site.inUnits_point (i : Site E) (O : E) (pos : 0 < A) (t : ℝ) :
    A • (i.inUnits O A).atStation t + O = i.atStation (i.station O + A*t) := by
  rw [atStation,smul_add]
  change A • (A⁻¹ • (i.foot O-O)) + A • (t • i.u) + O = _
  rw [smul_inv_smul₀ pos.ne',sub_add_eq_add_sub,sub_add_cancel,foot,atStation,
    atStation,add_smul,smul_smul,add_assoc]

namespace Nearest

theorem Skew.inUnits (sk : Skew L) (O : E) (pos : 0 < A) :
    Skew (fun x => (L x).inUnits O A) := by
  refine ⟨?_,sk.angle⟩
  intro x y ne t s eq
  have g := congrArg (fun Q => A • Q + O) eq
  dsimp only at g
  rw [Site.inUnits_point _ _ pos,Site.inUnits_point _ _ pos] at g
  exact sk.disjoint x y ne _ _ g

theorem Exact.inUnits (e : Exact L S X) (O : E) (pos : 0 < A) :
    Exact (fun x => (L x).inUnits O A) S (Site.moved O A X) := by
  intro x
  rw [e x]
  refine forall_congr' fun y => ?_
  rw [← sub_nonneg,← sub_nonneg (a:=(L x).inUnits O A |>.score _),
    Site.inUnits_gap,le_div_iff₀ (pow_pos pos 2),zero_mul]

theorem Mark.inUnits (a : Mark L S X r d) (O : E) (pos : 0 < A) :
    Mark (fun x => (L x).inUnits O A) S (Site.moved O A X) (r/A) (d/A) := by
  have e (x y : α) : dist (((L x).inUnits O A).foot (Site.moved O A X))
      (((L y).inUnits O A).foot (Site.moved O A X)) =
      dist ((L x).foot X) ((L y).foot X)/A := by
    rw [Site.inUnits_foot,Site.inUnits_foot,Site.moved,Site.moved,
      dist_eq_norm,dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,
      norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),div_eq_inv_mul]
  refine ⟨a.wins.inUnits O pos,div_pos a.pos pos,?_,?_,?_,?_⟩
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right a.cap pos.le
  · intro x hx
    rw [Site.inUnits_residual,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),
      a.radius x hx,div_eq_inv_mul]
  · intro x hx y hy
    rw [e]
    exact div_le_div_of_nonneg_right (a.spread x hx y hy) pos.le
  · obtain ⟨x,hx,y,hy,g⟩ := a.attained
    exact ⟨x,hx,y,hy,by rw [e,g]⟩

namespace Sample

variable (s : Sample E)

noncomputable def inUnits (O : E) (pos : 0 < A) : Sample E :=
  { s with
    L := fun x => (s.L x).inUnits O A
    skew := s.skew.inUnits O pos
    s :=
      { center := fun i => Site.moved O A (s.X i)
        diameter := fun i => s.d i/A
        radius := fun i => s.r i/A
        color := s.color
        inj := s.s.inj
        size := s.s.size
        mark := fun _ hi => (s.s.mark _ hi).inUnits O pos } }

theorem represents_inUnits (O : E) (pos : 0 < A) {P : Sample E → Prop}
    (p : P (s.inUnits O pos)) : Represents P s :=
  ⟨_,s.skew.inUnits O pos,(s.inUnits O pos).s,p⟩

noncomputable def Q (j : Finset s.label) (i : s.label) := (s.L i).foot (s.X j)

theorem shift (O : E) (j : Finset s.label) (i : s.label) :
    ‖(s.inUnits O one_pos).Q j i‖ = dist (s.Q j i) O := by
  change ‖((s.L i).inUnits O 1).foot (Site.moved O 1 (s.X j))‖ = _
  rw [Site.inUnits_foot,Site.moved,inv_one,one_smul,dist_eq_norm]
  rfl

theorem choose_role (a : Fin (s.k+2)) :
    ∃ x : Finset s.label → s.label, ∀ i ∈ s.M, x i ∈ i ∧ s.color (x i) = a := by
  have : Nonempty s.label := Fintype.card_pos_iff.mp s.positive
  choose! x mem eq using fun i hi => s.s.complete (S:=i) hi a
  exact ⟨x,fun i hi => ⟨mem i hi,eq i hi⟩⟩

theorem center_inj : Set.InjOn s.X (s.M : Set (Finset s.label)) := by
  intro i hi j hj eq
  ext x
  rw [(s.s.mark _ hi).wins x,(s.s.mark _ hj).wins x]
  change s.s.center i = s.s.center j at eq
  rw [eq]

end Sample
end Nearest
end Voronoi.Exponent
