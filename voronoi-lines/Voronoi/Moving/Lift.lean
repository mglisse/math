import Voronoi.Moving.Rank
import Voronoi.ContactPoints

/-!
# Scaled squared distances interpolate between the plane and three-space
-/

namespace Voronoi.Moving

open Kinetic Exponent Arbitrary Cubics Set Filter
open scoped Classical Topology RealInnerProductSpace
noncomputable section

variable {α β τ : Type} {m n r : ℕ} {a b c d t u v w x y z R ε δ : ℝ}
variable {i j k l h : α} {A B C D o p q : Plane} {X Y V : R3}
variable {U : α → ℝ → Plane} {M : α → Poles.Motion}

def scaled (M : α → Poles.Motion) (i : α) (δ : ℝ) (X : R3) :=
  (M i).proj δ (X 2) (X 0,X 1)

def delta (M : α → Poles.Motion) (i j : α) (δ : ℝ) (X : R3) :=
  scaled M j δ X - scaled M i δ X

def system (M : α → Poles.Motion) (i j k l : α) (δ : ℝ) (X : R3) : Z :=
  (delta M i j δ X,delta M i k δ X,delta M i l δ X)

theorem scaled_cd (M : α → Poles.Motion) (i : α) :
    ContDiff ℝ 1 (fun w : ℝ × R3 => scaled M i w.1 w.2) := by
  unfold scaled Poles.Motion.proj Poles.Motion.sq Poles.Motion.x Poles.Motion.y
  fun_prop (disch := intro; positivity)

theorem delta_cd (M : α → Poles.Motion) (i j : α) :
    ContDiff ℝ 1 (fun w : ℝ × R3 => delta M i j w.1 w.2) :=
  (scaled_cd M j).sub (scaled_cd M i)

theorem system_cd (M : α → Poles.Motion) (i j k l : α) :
    ContDiff ℝ 1 (fun w : ℝ × R3 => system M i j k l w.1 w.2) :=
  (delta_cd M i j).prodMk ((delta_cd M i k).prodMk (delta_cd M i l))

theorem delta_zero (M : α → Poles.Motion) (i j : α) (X : R3) : delta M i j 0 X = gap M i j X := by
  rw [gap,planeGap,coords,coords]
  simp only [delta,scaled,Poles.Motion.proj,Poles.Motion.sq,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,zero_mul,zero_div,sub_zero]
  rfl

theorem system_zero (M : α → Poles.Motion) (i j k l : α) :
    system M i j k l 0 = equations M i j k l := by
  funext X
  simp only [system,delta_zero,equations]

def stretch (δ : ℝ) (X : R3) := pt (δ*X 0) (δ*X 1) (X 2)

theorem stretch_inv (e : 0 < δ) (X : R3) : stretch δ⁻¹ (stretch δ X) = X := by
  simp only [stretch,pt_x,pt_y,pt_z,inv_mul_cancel_left₀ e.ne',pt_eta]

theorem stretch_ct (δ : ℝ) : Continuous (stretch δ) := by
  have E : Continuous (fun X => fun i : Fin 3 => stretch δ X i) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const.mul (PiLp.continuous_apply 2 _ 0)
    · exact continuous_const.mul (PiLp.continuous_apply 2 _ 1)
    · exact PiLp.continuous_apply 2 _ 2
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp E

def line (M : α → Poles.Motion) (δ : ℝ) (i : α) := Lines.affine ((M i).line δ)

def dist2 (L : AffineSubspace ℝ R3) (Y : R3) := Metric.infDist Y (L : Set R3)^2

theorem actual (M : α → Poles.Motion) (i : α) (δ : ℝ) (X : R3) :
    dist2 (line M δ i) (stretch δ X) = δ^2*scaled M i δ X := by
  rw [dist2,line,Lines.distance (Lines.affine_range _)]
  exact (M i).formula δ (X 2) (X 0,X 1)

variable [Fintype α]

def lines (M : α → Poles.Motion) (δ : ℝ) := Finset.univ.image (line M δ)

theorem best (e : 0 < δ) :
    line M δ i ∈ nearestLines (lines M δ) (stretch δ X) ↔ ∀ k, 0 ≤ delta M i k δ X := by
  have f (i k) : Metric.infDist (stretch δ X) (line M δ i : Set R3) ≤
      Metric.infDist (stretch δ X) (line M δ k : Set R3) ↔ 0 ≤ delta M i k δ X := by
    rw [← sq_le_sq₀ Metric.infDist_nonneg Metric.infDist_nonneg]
    change dist2 (line M δ i) _ ≤ dist2 (line M δ k) _ ↔ _
    rw [actual,actual,delta,sub_nonneg,mul_le_mul_iff_right₀ (sq_pos_of_pos e)]
  constructor
  · intro h k
    exact (f _ _).mp (h.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  intro h
  refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),?_⟩
  intro L hL
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hL
  exact (f _ _).mpr (h k)

end
end Voronoi.Moving
