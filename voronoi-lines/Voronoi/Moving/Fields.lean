import Voronoi.Moving.Det

/-!
# Three independent equations at a transverse moving circle
-/

namespace Voronoi.Moving

open Kinetic Exponent Arbitrary Cubics Set Filter
open scoped Classical Topology RealInnerProductSpace
noncomputable section

variable {α β τ : Type} {m n r : ℕ} {a b c d t u v w x y z R ε δ : ℝ}
variable {i j k l h : α} {A B C D o p q : Plane} {X Y V : R3}
variable {U : α → ℝ → Plane} {M : α → Poles.Motion}

def atTime (M : α → Poles.Motion) (i : α) (t : ℝ) : Plane :=
  !₂[(M i).x t,(M i).y t]

def flat (X : R3) : Plane := !₂[X 0,X 1]

def vec (t : ℝ) (o : Plane) := pt (o 0) (o 1) t

@[simp] theorem flat_vec (t : ℝ) (o : Plane) : flat (vec t o) = o := by
  ext i; fin_cases i <;> rfl

theorem vectors : Function.Injective (fun y : ℝ × Plane => vec y.1 y.2) := by
  rintro ⟨t,a⟩ ⟨u,b⟩ h
  change vec t a = vec u b at h
  exact Prod.ext (congrArg (fun x : R3 => x 2) h) (by simpa using congrArg flat h)

def planeGap (A B x : Plane) := dist B x ^ 2 - dist A x ^ 2

def gap (M : α → Poles.Motion) (i j : α) (X : R3) :=
  planeGap (atTime M i (X 2)) (atTime M j (X 2)) (flat X)

theorem shift (A B p q : Plane) :
    planeGap A B p - planeGap A B q = form A B (q 0-p 0) (q 1-p 1) := by
  simp only [planeGap,coords,form]
  ring

theorem combine (A B C D p q : Plane) (b : planeGap A B q = 0)
    (c : planeGap A C q = 0) :
    area A B C * (planeGap A D p - planeGap A D q) =
      area A D C * planeGap A B p + area A B D * planeGap A C p := by
  have E := shift A B p q
  have F := shift A C p q
  rw [b,sub_zero] at E
  rw [c,sub_zero] at F
  rw [shift A D p q,E,F]
  unfold area det form
  ring

def circ (M : α → Poles.Motion) (i j k : α) (t : ℝ) :=
  area (atTime M i t) (atTime M j t) (atTime M k t)

theorem circ_diff (M : α → Poles.Motion) (i j k : α) : Differentiable ℝ (circ M i j k) := by
  change Differentiable ℝ (fun t =>
    det ((M j).x t-(M i).x t) ((M j).y t-(M i).y t)
      ((M k).x t-(M i).x t) ((M k).y t-(M i).y t))
  unfold det Poles.Motion.x Poles.Motion.y
  fun_prop

theorem axis {f : ℝ → R3} (df : HasDerivAt f V 0) (k : Fin 3) :
    HasDerivAt (fun s => f s k) (V k) 0 :=
  (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) k).hasFDerivAt.comp_hasDerivAt 0 df

theorem gap_at (M : α → Poles.Motion) (i j : α) (t : ℝ) (o : Plane) :
    gap M i j (vec t o) = planeGap (atTime M i t) (atTime M j t) o := by
  rw [gap,flat_vec]
  rfl

variable {f : ℝ → R3}

theorem gap_speed (df : HasDerivAt f V 0) (Z : V 2 = 0) (M : α → Poles.Motion) (i j : α) :
    HasDerivAt (fun s => gap M i j (f s))
      (-form (atTime M i (f 0 2)) (atTime M j (f 0 2)) (V 0) (V 1)) 0 := by
  have z := axis df 2
  rw [Z] at z
  have X (l) : HasDerivAt (fun s => (M l).x (f s 2)) 0 0 := by
    simpa only [mul_zero] using (z.const_mul (M l).b).const_add (M l).a
  have Y (l) : HasDerivAt (fun s => (M l).y (f s 2)) 0 0 := by
    simpa only [mul_zero] using (z.const_mul (M l).d).const_add (M l).c
  have D (l) := (((X l).sub (axis df 0)).pow 2).add (((Y l).sub (axis df 1)).pow 2)
  simp only [gap,planeGap,coords,form]
  change HasDerivAt (fun s =>
    (((M j).x (f s 2)-f s 0)^2+((M j).y (f s 2)-f s 1)^2) -
    (((M i).x (f s 2)-f s 0)^2+((M i).y (f s 2)-f s 1)^2))
    (-(2*(((M j).x (f 0 2)-(M i).x (f 0 2))*V 0+
      ((M j).y (f 0 2)-(M i).y (f 0 2))*V 1))) 0
  convert (D j).sub (D i) using 1
  norm_num
  ring

end
end Voronoi.Moving
