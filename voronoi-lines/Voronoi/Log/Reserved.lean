import Voronoi.Log.Checkpoints
import Voronoi.Log.Return

/-!
# An early win supplies one projection center for both choices of pole
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
open Set Filter Split Exponent.Nearest LiftedSlice
open scoped Topology
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : α → Site E} {V : Finset α} {s : α → Bool} {F : α → α → Prop}
variable {U W : E} {l : ℕ}
variable {M : Wall E} {G : Gate E} {X Y : E} {i j x y : α} {a z u v : ℝ}

structure Occurs (A : α → Site E) (V : Finset α) (s : α → Bool)
    (x y : α) (X : E) (a z : ℝ) : Prop where
  win : Win A V s x y X
  left : ‖(A x).foot X‖^2 ∈ Set.Icc a z
  right : ‖(A y).foot X‖^2 ∈ Set.Icc a z

namespace Wall

open Frame Submodule
open scoped unitInterval

theorem on_segment {P Q : E} (sides : M.Splits P Q) :
    ∃ t ∈ I, inner ℝ (Gate.point P Q t) M.normal = M.offset := by
  let f (t : ℝ) := inner ℝ (Gate.point P Q t) M.normal
  have cont : Continuous f := by unfold f Gate.point; fun_prop
  have m : M.offset ∈ Set.Icc (f 1) (f 0) := by
    simpa [f,Gate.point] using And.intro sides.2.le sides.1.le
  exact intermediate_value_Icc' zero_le_one cont.continuousOn m

theorem align (seed : Frame E) {P Q : E} (sides : M.Splits P Q) :
    ∃ f : Frame E, f.e = direction M.normal := by
  have ne : M.normal ≠ 0 := by
    intro e
    have lt := sides.2.trans sides.1
    rw [e,inner_zero_right,inner_zero_right] at lt
    exact lt_irrefl _ lt
  exact ⟨seed.map (ℝ ∙ (seed.e-direction M.normal))ᗮ.reflection,
    reflection_sub (seed.norme.trans (dir_unit (norm_pos_iff.mpr ne)).symm)⟩

noncomputable def other (f : Frame E) : Frame E where
  N := -f.N
  T := f.T
  e := f.e
  normN := (norm_neg _).trans f.normN
  normT := f.normT
  norme := f.norme
  NT := by rw [inner_neg_left,f.NT,neg_zero]
  Ne := by rw [inner_neg_left,f.Ne,neg_zero]
  Te := f.Te
  split x := by rw [inner_neg_right,neg_smul,smul_neg,neg_neg]; exact f.split x

noncomputable def gates (f : Frame E) (O : E) (z : ℝ) (r : Bool) : Gate E :=
  if r then ⟨f,O,z⟩ else ⟨other f,O,z⟩

theorem passes {P Q O : E} {f : Frame E}
    (axis : f.e = direction M.normal) (atO : inner ℝ O M.normal = M.offset)
    (splits : M.Splits P Q) :
    (gates f O z true).Cuts P Q := by
  have nz : 0 < ‖M.normal‖ := by
    apply norm_pos_iff.mpr
    intro e
    have lt := splits.2.trans splits.1
    rw [e,inner_zero_right,inner_zero_right] at lt
    exact lt_irrefl _ lt
  have d (P : E) : (gates f O z true).dist P =
      ‖M.normal‖⁻¹*(inner ℝ P M.normal-M.offset) := by
    change inner ℝ (P-O) f.e = _
    rw [axis,direction,real_inner_smul_right,inner_sub_left,atO]
  exact ⟨by rw [d]; exact mul_pos (inv_pos.mpr nz) (sub_pos.mpr splits.1),
    by rw [d]; exact mul_neg_of_pos_of_neg (inv_pos.mpr nz) (sub_neg.mpr splits.2)⟩

theorem reserve (seed : Frame E) (sk : Skew A) (early : Occurs A V s i j Y a z)
    (first : M.Splits ((A i).foot Y) ((A j).foot Y)) :
    ∃ R : Bool → Gate E, ∀ ⦃x y X u v⦄, Occurs A V s x y X u v → z < u →
      M.Splits ((A x).foot X) ((A y).foot X) → ∃ r, Step (R r) A V s x y X u v := by
  obtain ⟨f,axis⟩ := align seed first
  obtain ⟨t,mt,eq⟩ := on_segment first
  let c := early.win.chord sk
  let O := c.point t
  have atO : inner ℝ O M.normal = M.offset := eq
  have lo : c.height t ≤ z := by
    unfold Chord.height
    have ha : ‖c.a‖^2 ≤ z := early.left.2
    have hb : ‖c.b‖^2 ≤ z := early.right.2
    nlinarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr mt.2),
      mul_le_mul_of_nonneg_left hb mt.1]
  refine ⟨gates f O z,?_⟩
  intro x y X u v w lt cuts
  have good := passes (z:=z) axis atO cuts
  have base : 2*inner ℝ X O-2*(A x).score X ≤ z :=
    ((w.win.chord sk).supported c mt).trans lo
  have high := lt.trans_le (good.level_bounds w.left w.right).1
  let p := (gates f O z true).crossing ((A x).foot X) ((A y).foot X)
  rcases le_total (inner ℝ (p-O) f.N) 0 with l|r
  · exact ⟨true,⟨w.win,good,base,high,l⟩,w.left,w.right⟩
  · refine ⟨false,⟨w.win,⟨good.pos,good.neg⟩,base,high,?_⟩,w.left,w.right⟩
    change inner ℝ (p-O) (-f.N) ≤ 0
    rwa [inner_neg_right,neg_nonpos]

end Wall

end Voronoi.Log
