import Voronoi.RealAlgebra.RootContinuity

/-!
# Continuous selection with finitely many parameter tests

An optional second list records extra signs on the selected
algebraic sample. This will control the balance of monomials.
-/

namespace Voronoi.RealAlgebra

open Polynomial Finset Filter Set
open scoped Classical Topology

variable {R : Type*} [CommRing R] {p q : R[X]} {s t : Finset R[X]}
variable {σ τ : R →+* ℝ} {a b c d x y z u v : ℝ} {n m : ℕ}

def Controls (U : Finset R) (s : Finset R[X]) : Prop :=
  ∀ ⦃σ τ : R →+* ℝ⦄, Agrees U σ τ → Agrees (data s) σ τ ∧ Lifts s σ τ

theorem control (s : Finset R[X]) : ∃ U : Finset R, Controls U s := by
  obtain ⟨U,p⟩ := projection s
  exact ⟨data s ∪ U,fun _ _ h => ⟨h.left,p h.right⟩⟩

variable {ι : Type*} [TopologicalSpace ι] {V : Set ι} {ρ : ι → R →+* ℝ}
variable {U : Finset R}

theorem Controls.root (h : Controls U s) (closed : ClosedUnderDeriv s)
    (param : Varies V ρ) (c : ∀ i ∈ V, Agrees U σ (ρ i))
    (hit : x ∈ zeros s σ) :
    ∃ Y : ι → ℝ, ContinuousOn Y V ∧ ∀ i ∈ V, Agrees s (up σ x) (up (ρ i) (Y i)) := by
  have pick (i) (hi : i ∈ V) := (h (c i hi)).2 x
  choose! Y matchAt using pick
  exact ⟨Y,root_continuous closed hit param (fun i hi => (h (c i hi)).1) matchAt,matchAt⟩

theorem Controls.algebraic (h : Controls U (enrich (samples s ∪ t)))
    (param : Varies V ρ) (c : ∀ i ∈ V, Agrees U σ (ρ i)) (x : ℝ) :
    ∃ y ∈ zeros (samples s) σ, Agrees s (up σ x) (up σ y) ∧
    ∃ Y : ι → ℝ, ContinuousOn Y V ∧ ∀ i ∈ V,
      Agrees (samples s ∪ t) (up σ y) (up (ρ i) (Y i)) := by
  obtain ⟨y,z,m⟩ := sample s σ x
  have hit : y ∈ zeros (enrich (samples s ∪ t)) σ := by
    obtain ⟨p,hp,nz,r⟩ := mem_zeros.mp z
    exact mem_zeros.mpr ⟨p,enrich_contains _ (Finset.mem_union.mpr (.inl hp)),nz,r⟩
  obtain ⟨Y,cont,g⟩ := h.root (enrich_closed _) param c hit
  exact ⟨y,z,m,Y,cont,fun i hi => (g i hi).mono (enrich_contains _)⟩

noncomputable def tests (s : Finset R[X]) : Finset R :=
  (control (enrich (samples s ∪ ∅))).choose

theorem select (param : Varies V ρ) (c : ∀ i ∈ V, Agrees (tests s) σ (ρ i)) (x : ℝ) :
    ∃ Y : ι → ℝ, ContinuousOn Y V ∧ ∀ i ∈ V, Agrees s (up σ x) (up (ρ i) (Y i)) := by
  have h : Controls (tests s) (enrich (samples s ∪ ∅)) := (control _).choose_spec
  obtain ⟨y,_,m,Y,cont,g⟩ := h.algebraic param c x
  exact ⟨Y,cont,fun i hi => m.trans ((g i hi).left.mono (fun _ hp => samples_self hp))⟩

end Voronoi.RealAlgebra
