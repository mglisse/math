import Voronoi.Moving.Branch
import Voronoi.Arbitrary.Isolated

/-!
# One singleton feature per isolated tie, including for nongeneric inputs
-/

namespace Voronoi.Moving

open Kinetic Exponent Arbitrary Cubics Set Filter
open scoped Classical Topology RealInnerProductSpace
noncomputable section

variable {α β τ : Type} {m n r : ℕ} {a b c d t u v w x y z R ε δ : ℝ}
variable {i j k l h : α} {A B C D o p q : Plane} {X Y V : R3}
variable {U : α → ℝ → Plane} {M : α → Poles.Motion}

variable [Fintype α]

omit [Fintype α] in
theorem Witness.least (w : Witness M δ X i j k l) (h : α) : 0 ≤ delta M i h δ X := by
  have v := w.tie
  simp only [system,Prod.mk_eq_zero] at v
  by_cases a : h = i
  · simp [delta,a]
  by_cases b : h = j
  · exact (b ▸ v.1).ge
  by_cases c : h = k
  · exact (c ▸ v.2.1).ge
  by_cases d : h = l
  · exact (d ▸ v.2.2).ge
  exact (w.above h a b c d).le

theorem Witness.forced (w : Witness M δ X i j k l) (e : 0 < δ)
    (s : nearestLines (lines M δ) (stretch δ Y) = nearestLines (lines M δ) (stretch δ X)) :
    system M i j k l δ Y = 0 := by
  have own (h) (t : delta M i h δ X = 0) : ∀ a, 0 ≤ delta M h a δ Y := by
    rw [← best e,s,best e]
    intro a
    have d := w.least a
    simp only [delta] at t d ⊢
    linarith
  have eq (h) (t : delta M i h δ X = 0) : delta M i h δ Y = 0 := by
    have d := own i (by simp [delta]) h
    have f := own h t i
    simp only [delta] at d f ⊢
    linarith
  have q := w.tie
  simp only [system,Prod.mk_eq_zero] at q ⊢
  exact ⟨eq _ q.1,eq _ q.2.1,eq _ q.2.2⟩

theorem stretch_inv' (e : 0 < δ) (X : R3) : stretch δ (stretch δ⁻¹ X) = X := by
  simpa only [inv_inv] using stretch_inv (inv_pos.mpr e) X

theorem Witness.cell (w : Witness M δ X i j k l) (e : 0 < δ) :
    {stretch δ X} ∈ lineDiagram (lines M δ) := by
  let S := {Y | nearestLines (lines M δ) Y = nearestLines (lines M δ) (stretch δ X)}
  have H : Isolated S (stretch δ X) := by
    have c := (stretch_ct δ⁻¹).continuousAt (x:=stretch δ X)
    have h : Tendsto (stretch δ⁻¹) (𝓝 (stretch δ X)) (𝓝 X) := by
      simpa only [stretch_inv e] using c.tendsto
    filter_upwards [h.eventually w.single] with Y q eq
    have d := q (w.forced e (by rw [stretch_inv' e]; exact eq))
    exact (stretch_inv' e Y).symm.trans (congrArg (stretch δ) d)
  have f : stretch δ X ∈ connectedComponentIn S (stretch δ X) :=
    mem_connectedComponentIn (show stretch δ X ∈ S from rfl)
  exact ⟨stretch δ X,Set.Subset.antisymm (Set.singleton_subset_iff.mpr f)
    (fun _ q => H.eq_of_pre isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) f q)⟩

end
end Voronoi.Moving
