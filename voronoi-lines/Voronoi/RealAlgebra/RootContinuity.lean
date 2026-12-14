import Voronoi.RealAlgebra.Pivot

/-!
# Continuous motion of an algebraic sample

At any solution choose a regular pivot from the derivative list.
Fixed test points immediately to its left and right remain on the
same sides of every matching root when the coefficients vary.
-/

namespace Voronoi.RealAlgebra

open Polynomial Finset Filter Set
open scoped Classical Topology

variable {R : Type*} [CommRing R] {p q : R[X]} {s t : Finset R[X]}
variable {σ τ : R →+* ℝ} {a b c d x y z u v : ℝ} {n m : ℕ}

variable {ι : Type*} {l : Filter ι} {ρ : ι → R →+* ℝ} {Y : ι → ℝ}

theorem up_tendsto (h : ∀ a, Tendsto (fun i => ρ i a) l (𝓝 (σ a)))
    (y : Tendsto Y l (𝓝 x)) (p : R[X]) :
    Tendsto (fun i => up (ρ i) (Y i) p) l (𝓝 (up σ x p)) := by
  induction p using Polynomial.induction_on' with
  | add p q a b =>
    simp only [map_add]
    exact a.add b
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial,map_mul,map_pow,up_C,up_X]
    exact (h a).mul (y.pow _)

theorem Pivot.near (g : Pivot s σ x p t) :
    ∀ᶠ u in 𝓝 x, Agrees t (up σ x) (up σ u) := by
  refine t.eventually_all.mpr ?_
  intro q hq
  by_cases e : up σ x q = 0
  · have nz := g.clean _ hq e
    exact Eventually.of_forall fun u => by rw [at_real,at_real,nz,eval_zero,eval_zero]
  · exact eventually_same (continuous_up _ _).continuousAt e

theorem Pivot.side (g : Pivot s σ x p t)
    (param : ∀ a, Tendsto (fun i => ρ i a) l (𝓝 (σ a)))
    (c : ∀ᶠ i in l, Agrees (data s) σ (ρ i))
    (matchAt : ∀ᶠ i in l, Agrees s (up σ x) (up (ρ i) (Y i)))
    (h : Agrees t (up σ x) (up σ u)) (ne : u ≠ x) :
    ∀ᶠ i in l, Same (u-x) (u-Y i) := by
  have sm : ∀ᶠ i in l, Agrees t (up σ u) (up (ρ i) u) := by
    refine t.eventually_all.mpr ?_
    intro q hq
    by_cases zero : up σ u q = 0
    · have eq := g.clean _ hq ((h _ hq).zero.mpr zero)
      filter_upwards [c] with i ci
      have m := (info ci (g.sub hq)).1.zero.mp eq
      rw [at_real,at_real,eq,m,eval_zero]
    · exact eventually_same (up_tendsto param tendsto_const_nhds q) zero
  have z : up σ u p ≠ 0 := (signed_change g.closed g.deriv g.root h).zero.not.mpr
    (mul_ne_zero g.regular (sub_ne_zero.mpr ne))
  filter_upwards [matchAt,sm,eventually_same (up_tendsto param tendsto_const_nhds p) z]
    with i w e v
  exact g.compare w h e v

theorem root_tendsto (closed : ClosedUnderDeriv s) (hit : x ∈ zeros s σ)
    (param : ∀ a, Tendsto (fun i => ρ i a) l (𝓝 (σ a)))
    (c : ∀ᶠ i in l, Agrees (data s) σ (ρ i))
    (matchAt : ∀ᶠ i in l, Agrees s (up σ x) (up (ρ i) (Y i))) :
    Tendsto Y l (𝓝 x) := by
  obtain ⟨p,t,g⟩ := pivot closed hit
  rw [tendsto_order]
  constructor
  · intro a h
    obtain ⟨u,i,m⟩ := ((g.near.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_set.mpr (Ioo_mem_nhdsLT h))).exists
    filter_upwards [g.side param c matchAt i m.2.ne] with j s
    exact m.1.trans (sub_neg.mp (s.neg.mp (sub_neg.mpr m.2)))
  · intro a h
    obtain ⟨u,i,m⟩ := ((g.near.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_set.mpr (Ioo_mem_nhdsGT h))).exists
    filter_upwards [g.side param c matchAt i m.1.ne'] with j s
    exact (sub_pos.mp (s.pos.mp (sub_pos.mpr m.1))).trans m.2

variable [TopologicalSpace ι] {V : Set ι}

def Varies (V : Set ι) (ρ : ι → R →+* ℝ) : Prop :=
  ∀ a, ContinuousOn (fun i => ρ i a) V

theorem Varies.extend (h : Varies V ρ) (c : ContinuousOn Y V) :
    Varies V (fun i => up (ρ i) (Y i)) :=
  fun p i hi => up_tendsto (fun a => (h a i hi).tendsto) (c i hi).tendsto p

theorem root_continuous (closed : ClosedUnderDeriv s) (hit : x ∈ zeros s σ)
    (param : Varies V ρ) (c : ∀ i ∈ V, Agrees (data s) σ (ρ i))
    (matchAt : ∀ i ∈ V, Agrees s (up σ x) (up (ρ i) (Y i))) :
    ContinuousOn Y V := by
  intro i hi
  have z : Y i ∈ zeros s (ρ i) := by
    obtain ⟨p,hp,nz,r⟩ := mem_zeros.mp hit
    exact mem_zeros.mpr ⟨p,hp,(info (c i hi) hp).1.zero.not.mp nz,(matchAt i hi p hp).zero.mp r⟩
  apply root_tendsto closed z (fun a => (param a _ hi).tendsto)
  · filter_upwards [self_mem_nhdsWithin] with j hj
    exact (c i hi).symm.trans (c j hj)
  · filter_upwards [self_mem_nhdsWithin] with j hj
    exact (matchAt i hi).symm.trans (matchAt j hj)

end Voronoi.RealAlgebra
