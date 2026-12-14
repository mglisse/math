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

variable {χ : Option ℕ}

theorem moved_inj (O : E) (p : 0 < A) : Function.Injective (Site.moved O A) := by
  intro X Y e
  have t := congrArg (fun x => A • x) e
  simpa only [Site.moved,smul_inv_smul₀ p.ne',sub_left_inj] using t

theorem ProperSites.inUnits (sk : ProperSites χ L) (O : E) (pos : 0 < A) :
    ProperSites χ (fun x => (L x).inUnits O A) := by
  cases χ
  · exact Skew.inUnits sk O pos
  · intro i j ne Y eq
    let X := A • Y + O
    have q : Site.moved O A X = Y := by
      simp only [X,Site.moved,add_sub_cancel_right,inv_smul_smul₀ pos.ne']
    rw [← q,Site.inUnits_foot,Site.inUnits_foot] at eq
    exact sk i j ne X (moved_inj O pos eq)

theorem Leads.inUnits (h : Leads χ L S X) (O : E) (pos : 0 < A) :
    Leads χ (fun i => (L i).inUnits O A) S (Site.moved O A X) := by
  cases χ
  · exact Exact.inUnits h O pos
  · intro i hi j
    rw [← sub_nonneg,Site.inUnits_gap]
    exact div_nonneg (sub_nonneg.mpr (h _ hi _)) (sq_nonneg _)

theorem Visible.inUnits {i j : α} (e : Visible L S X i j) (O : E) (pos : 0 < A) :
    Visible (fun z => (L z).inUnits O A) S (Site.moved O A X) i j := by
  obtain ⟨v,h,g⟩ := e
  refine ⟨v,?_,?_⟩
  · rw [Site.inUnits_foot,Site.inUnits_foot]
    simp only [Site.moved,real_inner_smul_right,inner_sub_right,h]
  · intro z m a b eq
    rw [← sub_eq_zero,Site.inUnits_gap,div_eq_zero_iff] at eq
    have t := g z m a b (sub_eq_zero.mp (eq.resolve_right (pow_ne_zero _ pos.ne')))
    rw [Site.inUnits_foot,Site.inUnits_foot]
    simp only [Site.moved,real_inner_smul_right,inner_sub_right]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right t _) (inv_pos.mpr pos)

theorem Checks.inUnits {k : ℕ} {M : Finset (Finset α)} {Y : Finset α → E}
    {c : α → Fin (k+2)} (h : Checks χ L M Y c) (O : E) (pos : 0 < A) :
    Checks χ (fun i => (L i).inUnits O A) M (fun U => Site.moved O A (Y U)) c := by
  cases χ
  · trivial
  · rename_i d
    change Recorded d L M Y c at h
    refine ⟨?_,fun U a W b e => h.once U a W b (moved_inj O pos e),?_⟩
    · intro U u i a j b ne
      rw [Site.inUnits_foot,Site.inUnits_foot]
      exact (moved_inj O pos).ne (h.separate U u i a j b ne)
    · intro V
      obtain ⟨Z,p,b⟩ := h.tests V
      refine ⟨Z.image (Site.moved O A),card_image_le.trans p,?_⟩
      intro U m out i mi j mj ne a e r
      exact (b U m (fun f => out (mem_image_of_mem _ f)) i mi j mj ne a e r).inUnits O pos

theorem Mark.inUnits (a : Mark L S X r d χ) (O : E) (pos : 0 < A) :
    Mark (fun x => (L x).inUnits O A) S (Site.moved O A X) (r/A) (d/A) χ := by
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

variable (s : Sample E χ)

noncomputable def inUnits (O : E) (pos : 0 < A) : Sample E χ :=
  { s with
    L := fun x => (s.L x).inUnits O A
    sites := s.sites.inUnits O pos
    s :=
      { center := fun i => Site.moved O A (s.X i)
        diameter := fun i => s.d i/A
        radius := fun i => s.r i/A
        color := s.color
        inj := s.s.inj
        size := s.s.size
        mark := fun _ hi => (s.s.mark _ hi).inUnits O pos
        checks := s.s.checks.inUnits O pos } }

theorem represents_inUnits (O : E) (pos : 0 < A) {P : Sample E χ → Prop}
    (p : P (s.inUnits O pos)) : Represents P s :=
  ⟨_,s.sites.inUnits O pos,(s.inUnits O pos).s,p⟩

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

theorem center_inj (s : Sample E) : Set.InjOn s.X (s.M : Set (Finset s.label)) := by
  intro i hi j hj eq
  ext x
  rw [(s.s.mark _ hi).wins x,(s.s.mark _ hj).wins x]
  change s.s.center i = s.s.center j at eq
  rw [eq]

end Sample
end Nearest
end Voronoi.Exponent
