import Voronoi.RealAlgebra.SmoothChoice

/-!
# Uniform exceptional parameters for differentiable selection
-/

namespace Voronoi.RealAlgebra

open Polynomial Finset Filter Set
open scoped Classical Topology

variable {R : Type*} [CommRing R] {p q : R[X]} {s t : Finset R[X]}
variable {σ τ : R →+* ℝ} {a b c d x y z u v : ℝ} {n m : ℕ}

theorem smooth_lift {ρ : ℝ → R →+* ℝ} (param : VarySmooth ρ a)
    (c : ∀ᶠ i in 𝓝 a, Agrees (tests s) σ (ρ i)) (x : ℝ) :
    ∃ Y : ℝ → ℝ, Smooth Y a ∧
      ∀ᶠ i in 𝓝 a, Agrees s (up σ x) (up (ρ i) (Y i)) := by
  have h : Controls (tests s) (enrich (samples s ∪ ∅)) := (control _).choose_spec
  obtain ⟨y,e⟩ := (h c.self_of_nhds).2 x
  have g : Agrees s (up σ x) (up (ρ a) y) := e.mono fun _ hr =>
    enrich_contains _ (Finset.mem_union.mpr (.inl (samples_self hr)))
  obtain ⟨Y,m,f⟩ := smooth_select param (c.mono fun _ j => c.self_of_nhds.symm.trans j) y
  exact ⟨Y,m,f.mono fun _ j => g.trans j⟩

namespace Context

variable {A : Type*}

theorem smooth_line (a : A) (t : ℝ) : VarySmooth ((line A).read a) t := by
  let σ := Pi.evalRingHom (fun _ : A => ℝ) a
  have g : VarySmooth (fun _ => σ) t :=
    fun p => ⟨_,hasStrictFDerivAt_const _ _⟩
  exact g.extend (Y:=id) ⟨_,hasStrictFDerivAt_id _⟩

theorem smooth_cuts (s : Finset (A → ℝ)[X]) :
    ∃ m : ℕ, ∀ a : A, ∃ C : Finset ℝ, C.card ≤ m ∧
      ∀ t ∉ C, ∀ᶠ r in 𝓝 t, Agrees s ((line A).read a t) ((line A).read a r) := by
  refine ⟨∑ p ∈ s, p.natDegree,?_⟩
  intro a
  let σ := Pi.evalRingHom (fun _ : A => ℝ) a
  refine ⟨zeros s σ,card_zeros _ _,?_⟩
  intro t ht
  unfold Agrees
  refine s.eventually_all.mpr ?_
  intro p hp
  by_cases z : p.map σ = 0
  · exact Eventually.of_forall fun r => by
      change Same (up σ t p) (up σ r p)
      rw [at_real,at_real,z,eval_zero,eval_zero]
  · exact eventually_same (continuous_up σ p).continuousAt
      (fun e => ht (mem_zeros.mpr ⟨_,hp,z,e⟩))

theorem three_lift {P : A → ℝ → ℝ → ℝ → ℝ → Prop}
    (h : (line A).next.next.next.formula
      (fun a z => P a z.1.1.1 z.1.1.2 z.1.2 z.2)) :
    ∃ m : ℕ, ∀ a : A, ∃ C : Finset ℝ, C.card ≤ m ∧ ∀ t ∉ C,
      (∃ x y z, P a t x y z) → ∃ U V W : ℝ → ℝ,
      Smooth U t ∧ Smooth V t ∧ Smooth W t ∧ ∀ᶠ r in 𝓝 t, P a r (U r) (V r) (W r) := by
  obtain ⟨s,e⟩ := h
  obtain ⟨m,c⟩ := smooth_cuts (tests (tests (tests s)))
  refine ⟨m,?_⟩
  intro a
  obtain ⟨C,d,move⟩ := c a
  refine ⟨C,d,?_⟩
  rintro t ht ⟨x,y,z,f⟩
  have b := smooth_line a t
  obtain ⟨U,u,p⟩ := smooth_select b (move _ ht) x
  have b' := b.extend u
  obtain ⟨V,v,i⟩ := smooth_lift b' p y
  obtain ⟨W,w,l⟩ := smooth_lift (b'.extend v) i z
  refine ⟨U,V,W,u,v,w,?_⟩
  exact l.mono fun r k => (e a (((t,x),y),z) (((r,U r),V r),W r) k).mp f

end Context

end Voronoi.RealAlgebra
