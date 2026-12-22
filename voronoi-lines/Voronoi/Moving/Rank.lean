import Voronoi.Moving.Fields

/-!
# An invertible three by three Jacobian from a simple crossing
-/

namespace Voronoi.Moving

open Kinetic Exponent Arbitrary Cubics Set Filter
open scoped Classical Topology RealInnerProductSpace
noncomputable section

variable {α β τ : Type} {m n r : ℕ} {a b c d t u v w x y z R ε δ : ℝ}
variable {i j k l h : α} {A B C D o p q : Plane} {X Y V : R3}
variable {U : α → ℝ → Plane} {M : α → Poles.Motion}

def equations (M : α → Poles.Motion) (i j k l : α) (X : R3) : Z :=
  (gap M i j X,gap M i k X,gap M i l X)

theorem components {f : ℝ → Z} (h : HasDerivAt f 0 0) :
    HasDerivAt (fun s => (f s).1) 0 0 ∧ HasDerivAt (fun s => (f s).2.1) 0 0 ∧
    HasDerivAt (fun s => (f s).2.2) 0 0 := by
  let g := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt 0 h,
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp g).hasFDerivAt.comp_hasDerivAt 0 h,
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp g).hasFDerivAt.comp_hasDerivAt 0 h⟩

/-- Eliminate the two horizontal coordinates using signed areas. No
smoothness of the supplied circumcenter path is needed for this step. -/
theorem rank (H : circ M i j k t ≠ 0) (o : ℝ → Plane)
    (tie : ∀ᶠ s in 𝓝 t, planeGap (atTime M i s) (atTime M j s) (o s) = 0 ∧
      planeGap (atTime M i s) (atTime M k s) (o s) = 0)
    (hit : planeGap (atTime M i t) (atTime M l t) (o t) = 0)
    (simple : v ≠ 0) (speed : HasDerivAt
      (fun s => planeGap (atTime M i s) (atTime M l s) (o s)) v t) :
    Full (equations M i j k l) (vec t (o t)) := by
  intro f V h df d
  let z (s : ℝ) := f s 2
  have E : z 0 = t := by unfold z; rw [h]; rfl
  have dz : HasDerivAt z (V 2) 0 := axis df _
  let F (k) (s) := gap M i k (f s)
  let W (s) := planeGap (atTime M i s) (atTime M l s) (o s)
  change W t = 0 at hit
  change HasDerivAt W v t at speed
  have Dw := (show HasDerivAt W v (z 0) by rw [E]; exact speed).comp 0 dz
  have H0 : F j 0 = 0 ∧ F k 0 = 0 ∧ F l 0 = 0 := by
    simp only [F,h,gap_at]
    exact ⟨tie.self_of_nhds.1,tie.self_of_nhds.2,hit⟩
  have near :
      (fun s => circ M i j k (z s) * (F l s - W (z s))) =ᶠ[𝓝 0]
      (fun s => circ M i l k (z s)*F j s + circ M i j l (z s)*F k s) := by
    have e : Tendsto z (𝓝 0) (𝓝 t) := E ▸ dz.continuousAt
    filter_upwards [e.eventually tie] with s q
    exact combine _ _ _ _ (flat (f s)) (o (z s)) q.1 q.2
  obtain ⟨a,b,c⟩ := components d
  change HasDerivAt (F j) 0 0 at a
  change HasDerivAt (F k) 0 0 at b
  change HasDerivAt (F l) 0 0 at c
  have B (j k) := (circ_diff M i j k (z 0)).hasDerivAt.comp 0 dz
  have L := (B j k).mul (c.sub Dw)
  have R := ((B l k).mul a).add ((B j l).mul b)
  have id := L.unique (R.congr_of_eventuallyEq near)
  simp only [Pi.sub_apply,Function.comp_apply,H0.1,H0.2.1,H0.2.2,E,hit] at id
  have Z : V 2 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero H simple)
    linear_combination -id
  have aj := (gap_speed df Z M i j).unique a
  have ak := (gap_speed df Z M i k).unique b
  have eq : f 0 2 = t := E
  rw [eq,neg_eq_zero] at aj ak
  obtain ⟨u,w⟩ := independent H aj ak
  ext i
  fin_cases i
  · exact u
  · exact w
  · exact Z

end
end Voronoi.Moving
