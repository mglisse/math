import Voronoi.Exponent.PolynomialVectors

/-!
# Three real coordinates, selection and component counts
-/

namespace Voronoi.RealAlgebra.Context

open Exponent Set Finset
open scoped Classical

variable {A W R : Type*} [CommRing R] {D : Context A W R}
variable {X Y : A → W → R3} {f g : A → W → ℝ} {F G : A → W → Prop}
variable {n m q l : ℕ}

noncomputable def point (x y z : ℝ) : R3 :=
  x • Frame.euclidean.N + y • Frame.euclidean.T + z • Frame.euclidean.e

noncomputable def xyz (x : (ℝ × ℝ) × ℝ) : R3 := point x.1.1 x.1.2 x.2

theorem point_poly {h : A → W → ℝ} (p : D.scalar f) (q : D.scalar g) (r : D.scalar h) :
    D.vector (fun a w => point (f a w) (g a w) (h a w)) :=
  (((D.vector_const (fun _ => Frame.euclidean.N)).smul p).add
    ((D.vector_const (fun _ => Frame.euclidean.T)).smul q)).add
    ((D.vector_const (fun _ => Frame.euclidean.e)).smul r)

theorem point_onto (x : R3) : ∃ a b c, point a b c = x :=
  ⟨_,_,_,(Frame.euclidean.split x).symm⟩

theorem exists_space {P : A → W → R3 → Prop}
    (p : D.next.next.next.formula
      (fun a w => P a w.1.1.1 (point w.1.1.2 w.1.2 w.2))) :
    D.formula (fun a w => ∃ X, P a w X) := by
  have holds : D.formula (fun a w => ∃ x y z, P a w (point x y z)) := by
    apply formula.exists_real
    apply formula.exists_real
    apply formula.exists_real
    exact p
  refine holds.congr ?_
  intro a w
  constructor
  · rintro ⟨x,y,z,h⟩
    exact ⟨_,h⟩
  · rintro ⟨X,h⟩
    obtain ⟨x,y,z,rfl⟩ := point_onto X
    exact ⟨_,_,_,h⟩

theorem last_space (D : Context A W R) :
    D.next.next.next.vector (fun _ w => point w.1.1.2 w.1.2 w.2) :=
  point_poly D.last.lift.lift D.next.last.lift D.next.next.last

theorem xyz_cont : Continuous xyz := by unfold xyz point; fun_prop

theorem space_bound {P : A → R3 → Prop}
    (h : (line A).next.next.formula (fun a w => P a (xyz w))) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ a : A, ∃ tag : R3 → Fin n, ∀ x y, P a x → tag x = tag y →
      JoinedIn {z | P a z} x y := by
  let c (x : R3) := ((inner ℝ x Frame.euclidean.N,inner ℝ x Frame.euclidean.T),
    inner ℝ x Frame.euclidean.e)
  have eq (x) : xyz (c x) = x := (Frame.euclidean.split x).symm
  obtain ⟨n,pos,f⟩ := (line_paths A).next.next.bound h
  refine ⟨n,pos,?_⟩
  intro a
  obtain ⟨k,g⟩ := f a
  refine ⟨k ∘ c,?_⟩
  intro x y hx e
  have z := (g (c x) (c y) (by rwa [eq]) e).map xyz_cont
  rw [eq,eq] at z
  exact z.mono fun _ ⟨w,hw,h⟩ => h ▸ hw

theorem xyz_poly (A : Type*) : (line A).next.next.vector (fun _ w => xyz w) :=
  point_poly (scalar_line A).lift.lift (line A).last.lift (line A).next.last

end Voronoi.RealAlgebra.Context
