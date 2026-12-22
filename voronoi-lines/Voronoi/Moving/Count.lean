import Voronoi.Moving.Singleton

/-!
# One thickness preserves any finite list of simultaneous or separate flips
-/

namespace Voronoi.Moving

open Kinetic Exponent Arbitrary Cubics Set Filter
open scoped Classical Topology RealInnerProductSpace
noncomputable section

variable {α β τ : Type} {m n r : ℕ} {a b c d t u v w x y z R ε δ : ℝ}
variable {i j k l h : α} {A B C D o p q : Plane} {X Y V : R3}
variable {U : α → ℝ → Plane} {M : α → Poles.Motion}

variable [Fintype α] {T : Finset (ℝ × Plane)}

theorem transfer (H : ∀ x ∈ T, FlipAt (atTime M) x.1 x.2) :
    ∃ δ > 0, ∃ f : ↥T → R3, Function.Injective f ∧
      ∀ x, {f x} ∈ lineDiagram (lines M δ) := by
  choose G z c u using fun x : T => persist (H x.val x.property)
  have f (x y : T) : ∀ᶠ δ in 𝓝 (0:ℝ), x ≠ y → G x δ ≠ G y δ := by
    by_cases h : x = y
    · exact Eventually.of_forall fun _ k => (k h).elim
    have d : G x 0 ≠ G y 0 := by
      rw [z x,z y]
      exact fun q => h (Subtype.ext (vectors (a₁:=x.val) (a₂:=y.val) q))
    filter_upwards [((c x).sub (c y)).eventually_ne (sub_ne_zero.mpr d)] with δ v _ u
    exact v (sub_eq_zero.mpr u)
  have inv : ∀ᶠ δ in 𝓝 (0:ℝ), Function.Injective (fun x => G x δ) :=
    (eventually_all.mpr fun x => eventually_all.mpr (f x)).mono fun _ H x y h =>
      by_contradiction fun e => H x y e h
  obtain ⟨δ,p,v,w⟩ := (eventually_mem_nhdsWithin.and
    ((inv.and (eventually_all.mpr u)).filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))).exists
  refine ⟨δ,p,fun x => stretch δ (G x δ),?_,?_⟩
  · intro x y e
    have h := congrArg (stretch δ⁻¹) e
    rw [stretch_inv p,stretch_inv p] at h
    exact v h
  intro x
  obtain ⟨i,j,k,l,W⟩ := w x
  exact W.cell p

def rep (a b : α → Plane) (i : α) : Poles.Motion := ⟨a i 0,b i 0,a i 1,b i 1⟩

omit [Fintype α] in
theorem rep_eq (a b : α → Plane) : atTime (rep a b) = fun i t => a i + t • b i := by
  funext i t
  ext k
  rcases (show k = 0 ∨ k = 1 from by omega) with rfl|rfl
  · change a i 0+b i 0*t = a i 0+t*b i 0
    ring
  · change a i 1+b i 1*t = a i 1+t*b i 1
    ring

theorem lift_flips [Nonempty α] {a b : α → Plane}
    (H : ∀ x ∈ T, FlipAt (fun i s => a i + s • b i) x.1 x.2) :
    ∃ L : Finset (AffineSubspace ℝ R3), L.Nonempty ∧ L.card ≤ Fintype.card α ∧
      (∀ j ∈ L, Module.finrank ℝ j.direction = 1) ∧
      ∃ f : ↥T → R3, Function.Injective f ∧ ∀ x, {f x} ∈ lineDiagram L := by
  rw [← rep_eq a b] at H
  obtain ⟨δ,_,f,u,v⟩ := transfer H
  refine ⟨lines (rep a b) δ,Finset.univ_nonempty.image _,?_,?_,f,u,v⟩
  · exact Finset.card_image_le.trans_eq Finset.card_univ
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  exact Lines.dimension _

end
end Voronoi.Moving
