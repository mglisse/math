import Voronoi.Flips.Marks

/-!
# The degree-four test for cocircularity
-/

namespace Voronoi.Flips

open Moving Kinetic Exponent Exponent.Nearest Arbitrary Cubics Set Filter
open scoped Classical Topology RealInnerProductSpace
noncomputable section

variable {α β τ : Type} {m n r : ℕ} {a b c d t u v w x y z R ε δ : ℝ}
variable {i j k l h : α} {A B C D o p q : Plane} {X Y V : R3}
variable {U : α → ℝ → Plane} {M : α → Poles.Motion}
variable {η : α → ℝ} {S : Finset α} {U₁ U₂ : Poles.Motion}

open Polynomial

def Represents (n : ℕ) (f : ℝ → ℝ) :=
  ∃ q : Polynomial ℝ, q.natDegree ≤ n ∧ ∀ t, q.eval t = f t

namespace Represents

variable {f g : ℝ → ℝ}

theorem aff (a b : ℝ) : Represents 1 (fun t => a+b*t) := by
  refine ⟨Polynomial.C a + Polynomial.C b * Polynomial.X,?_,by simp⟩
  apply natDegree_add_le_of_degree_le
  · simp
  exact (natDegree_C_mul_le _ _).trans (by simp)

theorem sub (x : Represents n f) (y : Represents n g) :
    Represents n (fun t => f t - g t) := by
  obtain ⟨p,h,e⟩ := x
  obtain ⟨q,d,u⟩ := y
  exact ⟨p-q,(natDegree_sub_le _ _).trans (max_le h d),by simp [e,u]⟩

theorem mul (x : Represents m f) (y : Represents n g) :
    Represents (m+n) (fun t => f t * g t) := by
  obtain ⟨p,h,e⟩ := x
  obtain ⟨q,d,u⟩ := y
  exact ⟨p*q,(natDegree_mul_le).trans (Nat.add_le_add h d),by simp [e,u]⟩

theorem area_time (M : α → Poles.Motion) (i j k : α) : Represents 2 (circ M i j k) := by
  have x (a) := (aff (M a).a (M a).b).sub (aff (M i).a (M i).b)
  have y (a) := (aff (M a).c (M a).d).sub (aff (M i).c (M i).d)
  exact ((x j).mul (y k)).sub ((y j).mul (x k))

theorem square_time (M : α → Poles.Motion) (i : α) :
    Represents 2 (fun t => dist (atTime M i t) 0 ^ 2) := by
  obtain ⟨P,h,e⟩ := aff (M i).a (M i).b
  obtain ⟨Q,d,u⟩ := aff (M i).c (M i).d
  refine ⟨P^2+Q^2,?_,?_⟩
  · apply natDegree_add_le_of_degree_le <;> rw [natDegree_pow] <;> omega
  intro t
  simp only [coords]
  simp [e,u,atTime,Poles.Motion.x,Poles.Motion.y]

end Represents

/-- Eliminate the two coordinates of the center by evaluating the
gap on the fourth site from the gaps on the first three. -/
def test (M : α → Poles.Motion) (i j k l : α) (t : ℝ) :=
  let g (j) := planeGap (atTime M i t) (atTime M j t) 0
  circ M i j k t*g l - circ M i l k t*g j - circ M i j l t*g k

theorem degree (M : α → Poles.Motion) (i j k l : α) : Represents 4 (test M i j k l) := by
  have x (j) := (Represents.square_time M j).sub (Represents.square_time M i)
  have y := Represents.area_time M i
  exact (((y j k).mul (x l)).sub ((y l k).mul (x j))).sub ((y j l).mul (x k))

theorem test_at (b : planeGap (atTime M i t) (atTime M j t) p = 0)
    (c : planeGap (atTime M i t) (atTime M k t) p = 0) :
    test M i j k l t = circ M i j k t * planeGap (atTime M i t) (atTime M l t) p := by
  have e := combine _ _ _ (atTime M l t) 0 p b c
  simp only [test,circ]
  linear_combination e

end
end Voronoi.Flips
