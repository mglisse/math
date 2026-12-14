import Voronoi.RealAlgebra.SmoothRoot

/-!
# Differentiable selection away from finitely many cuts
-/

namespace Voronoi.RealAlgebra

open Polynomial Finset Filter Set
open scoped Classical Topology

variable {R : Type*} [CommRing R] {p q : R[X]} {s t : Finset R[X]}
variable {σ τ : R →+* ℝ} {a b c d x y z u v : ℝ} {n m : ℕ}

variable {ρ : ℝ → R →+* ℝ}

/-- The sign-preserving witness can be selected strictly differentiably
at the base parameter. Its value need not be the original witness. -/
theorem smooth_select (param : VarySmooth ρ a)
    (c : ∀ᶠ i in 𝓝 a, Agrees (tests s) (ρ a) (ρ i)) (x : ℝ) :
    ∃ Y : ℝ → ℝ, Smooth Y a ∧
      ∀ᶠ i in 𝓝 a, Agrees s (up (ρ a) x) (up (ρ i) (Y i)) := by
  let V := enrich (samples s ∪ (∅ : Finset R[X]))
  have h : Controls (tests s) V := (control _).choose_spec
  obtain ⟨y,z,m⟩ := sample s (ρ a) x
  have hit : y ∈ zeros V (ρ a) := by
    obtain ⟨p,hp,nz,r⟩ := mem_zeros.mp z
    exact mem_zeros.mpr ⟨p,enrich_contains _ (Finset.mem_union.mpr (.inl hp)),nz,r⟩
  have pick (i) (hi : Agrees (tests s) (ρ a) (ρ i)) := (h hi).2 y
  choose! Y use using pick
  have cont : ∀ p : R, Tendsto (fun t => ρ t p) (𝓝 a) (𝓝 (ρ a p)) :=
    fun p => (param p).choose_spec.continuousAt
  have e := c.mono fun i hi => use i hi
  have conv := root_tendsto (enrich_closed _) hit cont (c.mono fun _ hi => (h hi).1) e
  have eq : Y a = y := by
    apply eq_of_forall_dist_le
    exact fun ε hε => ((Metric.tendsto_nhds.mp conv ε hε).self_of_nhds).le
  have cy : ContinuousAt Y a := by
    unfold ContinuousAt
    rw [eq]
    exact conv
  obtain ⟨p,t,k⟩ := pivot (enrich_closed _) hit
  have zero := e.mono (fun _ hw => (hw _ k.mem).zero.mp k.root)
  have nz : up (ρ a) (Y a) (derivative p) ≠ 0 := by rw [eq]; exact k.regular
  refine ⟨Y,param.root cy zero nz,?_⟩
  exact e.mono fun i hi => m.trans (hi.mono fun _ hp =>
    enrich_contains _ (Finset.mem_union.mpr (.inl (samples_self hp))))

end Voronoi.RealAlgebra
