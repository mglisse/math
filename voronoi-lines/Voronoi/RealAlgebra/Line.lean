import Voronoi.RealAlgebra.Formulas

/-!
# Uniform cuts on the real line
-/

namespace Voronoi.RealAlgebra

open Polynomial Finset Filter Set
open scoped Classical Topology

variable {R : Type*} [CommRing R] {p q : R[X]} {s t : Finset R[X]}
variable {σ τ : R →+* ℝ} {a b c d x y z u v : ℝ} {n m : ℕ}

namespace Context

variable {A : Type*}

def ConstantOff (F : ℝ → Prop) (C : Finset ℝ) :=
  ∀ ⦃u v : ℝ⦄, (∀ t ∈ Icc u v, t ∉ C) →
    ∀ x ∈ Icc u v, ∀ y ∈ Icc u v, F x → F y

def ChoiceOff (F : ℝ → ℝ → Prop) (C : Finset ℝ) :=
  ∀ ⦃u v : ℝ⦄, (∀ t ∈ Icc u v, t ∉ C) → (∃ x ∈ Icc u v, ∃ y, F x y) →
    ∃ Y : ℝ → ℝ, ContinuousOn Y (Icc u v) ∧ ∀ x ∈ Icc u v, F x (Y x)

theorem varies_line (a : A) (V : Set ℝ) : Varies V ((line A).read a) :=
  fun p => (continuous_up _ p).continuousOn

theorem uniform_line (s : Finset (A → ℝ)[X]) :
    ∃ m : ℕ, ∀ a : A, ∃ C : Finset ℝ, C.card ≤ m ∧
      ∀ ⦃u v : ℝ⦄, (∀ t ∈ Icc u v, t ∉ C) → ∀ x ∈ Icc u v, ∀ y ∈ Icc u v,
        Agrees s ((line A).read a x) ((line A).read a y) := by
  refine ⟨∑ p ∈ s, p.natDegree,?_⟩
  intro a
  let σ := Pi.evalRingHom (fun _ : A => ℝ) a
  exact ⟨zeros s σ,card_zeros _ _,fun _ _ clear _ hx _ hy =>
    agrees_without_zero fun z hz => clear z (Set.ordConnected_Icc.uIcc_subset hx hy hz)⟩

theorem cuts {F : A → ℝ → Prop} (h : (line A).formula F) :
    ∃ m : ℕ, ∀ a : A, ∃ C : Finset ℝ, C.card ≤ m ∧ ConstantOff (F a) C := by
  obtain ⟨s,g⟩ := h
  obtain ⟨m,step⟩ := uniform_line s
  refine ⟨m,?_⟩
  intro a
  obtain ⟨C,c,h⟩ := step a
  exact ⟨C,c,fun _ _ z x hx y hy => (g a x y (h z _ hx _ hy)).mp⟩

theorem choice {F : A → ℝ → ℝ → Prop}
    (h : (line A).next.formula (fun a w => F a w.1 w.2)) :
    ∃ m : ℕ, ∀ a : A, ∃ C : Finset ℝ, C.card ≤ m ∧ ChoiceOff (F a) C := by
  obtain ⟨s,g⟩ := h
  obtain ⟨m,step⟩ := uniform_line (tests s)
  refine ⟨m,?_⟩
  intro a
  obtain ⟨C,c,h⟩ := step a
  refine ⟨C,c,?_⟩
  rintro u v clear ⟨x,hx,y,f⟩
  obtain ⟨Y,cont,win⟩ := select (varies_line a (Icc u v)) (h clear x hx) y
  exact ⟨Y,cont,fun t ht => (g a (x,y) (t,Y t) (win t ht)).mp f⟩

end Context

end Voronoi.RealAlgebra
