import Voronoi.Transverse.Sizes

/-!
# Uniform diameter tests in one coordinate system
-/

namespace Voronoi.Transverse

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α β γ ι κ : Type} {n m k b q : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3 χ} {G : TestGraph S q} {N : R3}
variable {K H ξ C c η δ M R : ℝ} {D : ℕ}
variable {τ ε B D₀ : ℝ} {u v X Y U V : R3} {i j : Finset S.label} {x y : S.label}

variable {F : S.label → S.label → Prop} {r s : Fin (S.k+2)}
variable {e f₀ : Bool}

theorem distant (h : Positioned S) (hi : i ∈ S.M) (hH : 201 ≤ H)
    (ht : H*S.d i < S.r i) : Pose S i := by
  refine ⟨hi,?_,h i hi⟩
  obtain ⟨x,hx,_⟩ := Sample.far hi
  have r : ‖S.X i-S.Q i x‖ = S.r i := (S.s.mark i hi).radius _ hx
  linarith only [norm_sub_le (S.X i) (S.Q i x),h i hi x hx,r,ht,
    mul_le_mul_of_nonneg_right hH (S.positive_d i hi).le]

def tag (S : Sample R3 χ) (H δ : ℝ) (u : R3 → α) (v : R3 → β)
    (i : Finset S.label) (x y : S.label) :=
  (decide (S.r i ≤ H*S.d i),u (LargeDiameter.view S i),v (view S i),flag S δ i x,flag S δ i y)

def Plan (H : ℝ) (u : R3 → α) (v : R3 → β) : Prop :=
  (∀ X Y, ‖X‖ ≤ H+201 → ‖Y‖ ≤ H+201 → u X = u Y → ‖X-Y‖ < 1/16) ∧
  (∀ X Y, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 → v X = v Y → ‖X-Y‖ < 1)

theorem charts {u : R3 → α} {v : R3 → β} {c : Bool × α × β × Bool × Bool}
    (p : Parameters τ K η ε B) (h : Positioned S) (sep : Separated τ S)
    (mesh : Plan (H₀ K B) u v) (color : RoleGraph S F r s)
    (one : ∀ i ∈ S.M, ∃ x y, F x y ∧ S.Hit i x y ∧ tag S (H₀ K B) δ u v i x y = c) :
    LargeDiameter.Close (H₀ K B) S ∨
      (Cap τ K B S ∧ Fixed S δ F c.2.2.2.1 c.2.2.2.2) := by
  have eq (i) (hi : i ∈ S.M) :
      decide (S.r i ≤ H₀ K B*S.d i) = c.1 ∧
      u (LargeDiameter.view S i) = c.2.1 ∧ v (view S i) = c.2.2.1 := by
    obtain ⟨_,_,_,_,g⟩ := one i hi
    exact ⟨congrArg Prod.fst g,congrArg (fun z => z.2.1) g,congrArg (fun z => z.2.2.1) g⟩
  by_cases a : c.1 = true
  · have near : LargeDiameter (H₀ K B) S :=
      ⟨h,fun i hi => of_decide_eq_true ((eq _ hi).1.trans a)⟩
    exact .inl ⟨near,fun i hi j hj =>
      mesh.1 _ _ (near.bounded i hi) (near.bounded j hj)
        ((eq i hi).2.1.trans (eq j hj).2.1.symm)⟩
  have far : SmallDiameter (H₀ K B) S :=
    ⟨h,fun i hi => lt_of_not_ge (of_decide_eq_false
      ((eq i hi).1.trans (Bool.eq_false_iff.mpr a)))⟩
  have bound : 201 ≤ H₀ K B := by
    unfold H₀ C₀
    linarith only [span_pos p.toRatios]
  have z (i) (hi : i ∈ S.M) := distant h hi bound (far.2 i hi)
  refine .inr ⟨⟨sep,far,z,fun i hi j hj => (mesh.2 _ _ (z i hi).unit.le
    (z j hj).unit.le ((eq i hi).2.2.trans (eq j hj).2.2.symm)).le⟩,?_,r,s,color⟩
  intro i hi
  obtain ⟨x,y,g,m,l⟩ := one i hi
  exact ⟨x,y,g,m,congrArg (fun z => z.2.2.2.1) l,congrArg (fun z => z.2.2.2.2) l⟩

end
end Voronoi.Transverse
