import Voronoi.LinearSlice.Horizontal

/-!
# Finitely many common directions of progress
-/

namespace Voronoi.LinearSlice

open Exponent Nearest LiftedSlice Log.Wall Reach Finset Exponent.Count Short
open scoped Classical
noncomputable section

variable {α β : Type} {b n m k q l h : ℕ}
variable {X Y P Q U W D : R3} {p a z H r t : ℝ} {M : Site R3}
variable {A : α → Site R3} {V : Finset α} {s : α → Bool} {i j c d : α}
variable {f : View}
variable {F T : α → α → Prop} {left : α → Prop} {L R B : Fin b → ℝ}

def PointsTo (U X : R3) := 2/5 ≤ inner ℝ X U

def Axes (d : ℕ) (g : Fin d → R3) :=
  (∀ i, ‖g i‖ = 1) ∧ ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 →
    ∃ i, PointsTo (g i) x ∧ (PointsTo (g i) y ∨ PointsTo (-(g i)) y)

theorem aligned (x y : R3) (a : ‖x‖ = 1) (b : ‖y‖ = 1) (c : 0 ≤ inner ℝ x y) :
    ∃ U, ‖U‖ = 1 ∧ 1/2 ≤ inner ℝ x U ∧ 1/2 ≤ inner ℝ y U := by
  have p : 0 < ‖x+y‖ := by
    have e := norm_add_sq_real x y
    rw [a,b] at e
    nlinarith only [norm_nonneg (x+y),e,c]
  have h : ‖x+y‖ ≤ 2 := by linarith only [norm_add_le x y,a,b]
  refine ⟨_,Frame.dir_unit p,?_,?_⟩
  · rw [Frame.direction,real_inner_smul_right,le_inv_mul_iff₀ p,inner_add_right,
      real_inner_self_eq_norm_sq,a]
    linarith only [h,c]
  · rw [Frame.direction,real_inner_smul_right,le_inv_mul_iff₀ p,inner_add_right,
      real_inner_self_eq_norm_sq,b,real_inner_comm x y]
    linarith only [h,c]

theorem near {x : R3} (a : ‖x‖ = 1) (c : 1/2 ≤ inner ℝ x U) (l : ‖U-W‖ < 1/10) :
    PointsTo W x := by
  have p := (abs_le.mp (abs_real_inner_le_norm x (U-W))).2
  rw [inner_sub_right,a,one_mul] at p
  unfold PointsTo
  linarith only [p,c,l]

theorem dense_axes : ∃ d, ∀ P : R3 → Prop,
    (∀ x, ‖x‖ = 1 → ∃ y, ‖y‖ = 1 ∧ ‖x-y‖ < 1/20 ∧ P y) →
    ∃ g, Axes d g ∧ ∀ i, P (g i) := by
  obtain ⟨d,r,w⟩ := mesh R3 1 (by norm_num : (0:ℝ) < 1/20)
  refine ⟨d,?_⟩
  intro P dense
  have pick (i : Fin d) : ∃ u : R3, ‖u‖ = 1 ∧ ∀ x, ‖x‖ = 1 → r x = i → ‖x-u‖ < 1/20 := by
    by_cases some : ∃ x, ‖x‖ = 1 ∧ r x = i
    · obtain ⟨x,g,e⟩ := some
      exact ⟨x,g,fun y h t => w y x h.le g.le (t.trans e.symm)⟩
    · exact ⟨_,Frame.euclidean.normN,fun x h e => (some ⟨x,h,e⟩).elim⟩
  choose u norm hit using pick
  choose g unit fit spec using fun i => dense (u i) (norm i)
  have z (i : Fin d) (x) (a : ‖x‖ = 1) (e : r x = i) : ‖x-g i‖ < 1/10 :=
    (norm_sub_le_norm_sub_add_norm_sub _ (u i) _).trans_lt
      (by linarith only [hit i x a e,fit i])
  refine ⟨g,⟨unit,?_⟩,spec⟩
  intro x y a b
  rcases le_total 0 (inner ℝ x y) with l|l
  · obtain ⟨u,h,s,t⟩ := aligned x y a b l
    exact ⟨r u,near a s (z _ _ h rfl),.inl (near b t (z _ _ h rfl))⟩
  · have neg : ‖-y‖ = 1 := by rw [norm_neg,b]
    obtain ⟨u,h,s,t⟩ := aligned x (-y) a neg (by rwa [inner_neg_right,neg_nonneg])
    exact ⟨r u,near a s (z _ _ h rfl),.inr (by
      simpa only [PointsTo,inner_neg_right,inner_neg_left] using near neg t (z _ _ h rfl))⟩

theorem axes : ∃ d g, Axes d g := by
  obtain ⟨d,h⟩ := dense_axes
  obtain ⟨g,b,_⟩ := h (fun _ => True) (fun x n => ⟨x,n,by norm_num,trivial⟩)
  exact ⟨d,g,b⟩

def aimed (a : Bool) (M : Site R3) := if a then M.u else -M.u

theorem norm_aimed (a : Bool) (M : Site R3) : ‖aimed a M‖ = 1 := by
  cases a <;> simp [aimed,M.unit]

theorem foot_eq {a : Bool} (w : side a (M.station X)) :
    M.foot X = M.p + |M.station X| • aimed a M := by
  unfold side at w
  unfold Site.foot Site.atStation aimed
  split at w
  · next e => rw [if_pos e,abs_of_nonneg w]
  · next e => rw [if_neg e,abs_of_nonpos w,neg_smul,smul_neg,neg_neg]

theorem up {a : Bool} (p : PointsTo U (aimed a M)) : inner ℝ M.u U ≠ 0 := by
  intro eq
  cases a <;> simp [aimed,PointsTo,eq] at p <;> norm_num at p

theorem advance {a : Bool} (unit : ‖U‖ = 1) (p : PointsTo U (aimed a M))
    (w : side a (M.station X)) (b : 100*‖M.p‖ < ‖M.foot X‖) :
    ‖M.foot X‖ < 3*inner ℝ (M.foot X) U := by
  have l := (abs_le.mp (abs_real_inner_le_norm M.p U)).1
  rw [unit,mul_one] at l
  have g : ‖M.foot X‖ ≤ ‖M.p‖ + |M.station X| := by
    rw [foot_eq w]
    refine (norm_add_le _ _).trans ?_
    simp [norm_smul,norm_aimed]
  have h := mul_le_mul_of_nonneg_left p (abs_nonneg (M.station X))
  have e := congrArg (fun x => inner ℝ x U) (foot_eq w)
  dsimp only at e
  rw [inner_add_left,real_inner_smul_left] at e
  linarith only [l,b,g,h,e,norm_nonneg M.p]

end
end Voronoi.LinearSlice
