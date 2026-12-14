import Voronoi.Exponent.Advance

/-!
# Diameters at least a fixed fraction of radius

Use X/d as the bounded vector, including at the origin. At two
marks with nearly the same vector and a factor two diameter gap,
every later foot has norm greater than a quarter of the earlier
diameter. This gives the entire ordered stage of §6.2.
-/

namespace Voronoi.Exponent.Nearest

open Finset Count Budget
open scoped Classical

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {q N : ℕ} {S : Sample E χ} {C : ℝ}

def LargeDiameter (C : ℝ) (S : Sample E χ) : Prop :=
  Positioned S ∧ ∀ i ∈ S.M, S.r i ≤ C*S.d i

def BoundedBand (C : ℝ) (S : Sample E χ) : Prop :=
  LargeDiameter C S ∧ OneBand S.M S.d

def SmallDiameter (C : ℝ) (S : Sample E χ) : Prop :=
  Positioned S ∧ ∀ i ∈ S.M, C*S.d i < S.r i

theorem Positioned.sub {U : Finset (Finset S.label)} (a : Positioned S) (h : U ⊆ S.M) :
    Positioned (S.within U h) := fun _ hi => a _ (h hi)

theorem LargeDiameter.sub {U : Finset (Finset S.label)} (a : LargeDiameter C S)
    (h : U ⊆ S.M) : LargeDiameter C (S.within U h) :=
  ⟨a.1.sub h,fun _ hi => a.2 _ (h hi)⟩

theorem SmallDiameter.sub {U : Finset (Finset S.label)} (a : SmallDiameter C S)
    (h : U ⊆ S.M) : SmallDiameter C (S.within U h) :=
  ⟨a.1.sub h,fun _ hi => a.2 _ (h hi)⟩

namespace LargeDiameter

noncomputable def view (S : Sample E χ) (i : Finset S.label) := (S.d i)⁻¹ • S.X i

theorem bounded (a : LargeDiameter C S) (i) (hi : i ∈ S.M) :
    ‖view S i‖ ≤ C+201 := by
  obtain ⟨x,hx,_⟩ := Sample.far hi
  have rad : ‖S.X i-S.Q i x‖ = S.r i := (S.s.mark i hi).radius _ hx
  have p := S.positive_d i hi
  rw [view,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),
    ← div_eq_inv_mul,div_le_iff₀ p]
  linarith only [norm_sub_norm_le (S.X i) (S.Q i x),rad,a.1 _ hi _ hx,a.2 _ hi]

def Close (C : ℝ) (S : Sample E χ) :=
  LargeDiameter C S ∧ ∀ i ∈ S.M, ∀ j ∈ S.M, ‖view S i-view S j‖ < 1/16

theorem advance (h : Close C S) (i) (hi : i ∈ S.M) (j) (hj : j ∈ S.M)
    (gap : 804*S.d i < S.d j) (x) (hx : x ∈ j) :
    (1/4)*S.d i ≤ ‖S.Q j x‖ := by
  obtain ⟨y,hy,z⟩ := Sample.far hi
  have near := h.2 _ hi _ hj
  have p := S.positive_d i hi
  have gain := Pressure.separated_direction (S.X i) (S.X j) (S.Q i y) (S.Q j x)
    (C:=1) (T:=S.d j) (d:=S.d i) p (by linarith only [p,gap]) p one_pos
    (by rw [one_mul]) z (by rw [mul_one]; exact near)
    (Sample.ball hi hy j x) (Sample.ball hj hx i y)
  linarith only [gain]

theorem solve [ProperSpace E] (f : Frame E) (components : LiftedSlice.Uniform E q N)
    (next : Solved (BoundedBand C) q (E:=E)) : Solved (LargeDiameter C) q (E:=E) := by
  let b := LiftedSlice.length q N
  have one : Solved (Close C) q (E:=E) := by
    refine next.bands 804 (2*b) (LiftedSlice.cost b) ?_
    intro S s
    refine ⟨S.d,S.positive_d,?_,fun U h w =>
      represents (show BoundedBand C (S.within U h) from ⟨s.1.sub h,w⟩)⟩
    intro a
    have d := a.advancing f components le_rfl (c:=1/4) (C:=201)
      (by norm_num) (by norm_num) (by norm_num) s.1.1 (advance s)
    exact d.grow (Nat.le_mul_of_pos_right _ (levels_pos S.n))
  refine one.mesh (C+201) (by norm_num : (0:ℝ) < 1/16) ?_
  intro S s
  exact ⟨view S,s.bounded,fun _ h near => represents ⟨s.sub h,near⟩⟩

end LargeDiameter

theorem cutoff_stage [ProperSpace E] (f : Frame E) (components : LiftedSlice.Uniform E q N)
    (bounded : Solved (BoundedBand C) q (E:=E))
    (small : Solved (SmallDiameter C) q (E:=E)) : Solved Positioned q (E:=E) := by
  refine (LargeDiameter.solve f components bounded).dichotomy small ?_
  intro S s
  let c := fun i => decide (S.r i ≤ C*S.d i)
  refine ⟨c,?_⟩
  intro i _
  have sub : (S.piece c i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  by_cases a : S.r i ≤ C*S.d i
  · refine .inl ⟨s.sub sub,?_⟩
    intro j hj
    have e : c j = c i := (S.inside (f:=c) (i:=i) (j:=j)).mp hj |>.2
    exact of_decide_eq_true (e.trans (decide_eq_true a))
  · refine .inr ⟨s.sub sub,?_⟩
    intro j hj
    have e : c j = c i := (S.inside (f:=c) (i:=i) (j:=j)).mp hj |>.2
    exact lt_of_not_ge (of_decide_eq_false (e.trans (decide_eq_false a)))

end Voronoi.Exponent.Nearest
