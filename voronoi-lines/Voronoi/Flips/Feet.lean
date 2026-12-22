import Voronoi.Flips.Slopes

/-!
# Contact coordinates after removing the horizontal scale
-/

namespace Voronoi.Flips

open Moving Kinetic Exponent Exponent.Nearest Arbitrary Cubics Set Filter
open scoped Classical Topology RealInnerProductSpace
noncomputable section

variable {α β τ : Type} {m n r : ℕ} {a b c d t u v w x y z R ε δ : ℝ}
variable {i j k l h : α} {A B C D o p q : Plane} {X Y V : R3}
variable {U : α → ℝ → Plane} {M : α → Poles.Motion}
variable {η : α → ℝ} {S : Finset α} {U₁ U₂ : Poles.Motion}

def base (U : Poles.Motion) (X : R3) := pt (U.x (X 2)) (U.y (X 2)) 0

def top (X : R3) := pt 0 0 (X 2)
def side (X : R3) := pt (X 0) (X 1) 0

/-- Subtract the vertical coordinate and divide by the horizontal
scale. The formula still makes sense when that scale vanishes. -/
def contact (U : Poles.Motion) (δ : ℝ) (X : R3) :=
  base U X + ⟪(U.line δ).u,side X-base U X⟫ • (U.line δ).u

theorem shift (L : Site R3) (Y D : R3) (r : ℝ) :
    L.foot (Y+r • D) = L.foot Y+r • (⟪L.u,D⟫ • L.u) := by
  rw [Site.foot,Site.station,inner_add_right,real_inner_smul_right,
    Site.foot,Site.station,Site.atStation,Site.atStation,add_smul,mul_smul]
  abel

theorem incident (U : Poles.Motion) (δ : ℝ) (X : R3) :
    (U.line δ).foot (top X + δ • base U X) = top X + δ • base U X := by
  let Q := pt (δ*U.a) (δ*U.c) 0
  let D := pt (δ*U.b) (δ*U.d) 1
  have E : top X + δ • base U X = Q + (X 2) • D := by
    ext i
    fin_cases i <;> simp [Q,D,top,base,Poles.Motion.x,Poles.Motion.y] <;> ring
  have d : D ≠ 0 := fun h => one_ne_zero (congrArg (fun p : R3 => p 2) h)
  rw [E]
  exact point_at (Q:=Q) d (X 2)

theorem foot (U : Poles.Motion) (δ : ℝ) (X : R3) :
    (U.line δ).foot (stretch δ X) = top X + δ • contact U δ X := by
  have E : stretch δ X = top X + δ • base U X + δ • (side X-base U X) := by
    rw [smul_sub]
    have s : stretch δ X = top X + δ • side X := by
      ext i
      fin_cases i <;> simp [top,side,stretch]
    rw [s]
    abel
  rw [E,shift,incident,contact,smul_add]
  abel

def across (U V : Poles.Motion) (δ : ℝ) (X : R3) :=
  let D := contact V δ X-contact U δ X
  D-⟪(U.line δ).u,D⟫ • (U.line δ).u

theorem residual (U V : Poles.Motion) (δ : ℝ) (X : R3) :
    (U.line δ).residual ((V.line δ).foot (stretch δ X)) = δ • across U V δ X := by
  let Y := (U.line δ).foot (stretch δ X)
  let D := contact V δ X-contact U δ X
  have e : (V.line δ).foot (stretch δ X) = Y + δ • D := by
    unfold Y D
    rw [foot,foot,smul_sub]
    abel
  have f : (U.line δ).foot Y = Y := by simp [Y,Site.foot]
  rw [e,Site.residual,shift,f]
  change _ = δ • (D-⟪(U.line δ).u,D⟫ • (U.line δ).u)
  conv_rhs => rw [smul_sub]
  abel

@[simp] theorem zero_contact (U : Poles.Motion) (X : R3) : contact U 0 X = base U X := by
  obtain ⟨_,x,y⟩ := direction U 0
  simp [contact,inner_pt,x,y,side,base]

@[simp] theorem zero_across (U V : Poles.Motion) (X : R3) :
    across U V 0 X = base V X - base U X := by
  obtain ⟨_,x,y⟩ := direction U 0
  simp [across,inner_pt,x,y,base]

end
end Voronoi.Flips
