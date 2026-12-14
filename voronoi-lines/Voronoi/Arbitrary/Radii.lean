import Voronoi.Arbitrary.Transfer

/-!
# Slicing simultaneous equalities at regular radii
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

def Radial (L : α → Site R3) (T : Finset α) (x : R3) (t : ℝ) (y : R3) :=
  ∃ v, inner ℝ (y-x) v = t ∧
    ∀ i ∈ T, ∀ j ∈ T, inner ℝ ((L i).foot y - (L j).foot y) v = 0

def Critical (L : α → Site R3) (T : Finset α) (x : R3) (t : ℝ) (y : R3) :=
  y ∈ ties L T ∧ inner ℝ (y-x) (y-x) = t^2 ∧ ¬ Radial L T x t y

theorem radius_deriv {Y : ℝ → R3} (d : HasDerivAt Y v t) (x : R3) :
    HasDerivAt (fun s => inner ℝ (Y s - x) (Y s - x)) (2*inner ℝ (Y t - x) v) t := by
  have g := (d.sub_const x).inner ℝ (d.sub_const x)
  rw [real_inner_comm (Y t - x) v,← two_mul] at g
  exact g

theorem no_critical_path {Y : ℝ → R3} (d : HasDerivAt Y v t)
    (h : ∀ᶠ s in 𝓝 t, Critical L T x s (Y s)) : False := by
  apply h.self_of_nhds.2.2
  refine ⟨v,?_,?_⟩
  · have e : (fun s => inner ℝ (Y s-x) (Y s-x)) =ᶠ[𝓝 t] (fun s => s^2) :=
      h.mono fun _ k => k.2.1
    have g := ((radius_deriv d x).congr_of_eventuallyEq e.symm).unique
      ((hasDerivAt_id' t).pow 2)
    norm_num at g
    linarith only [g]
  · intro i hi j hj
    have e : (fun s => (L i).score (Y s) - (L j).score (Y s)) =ᶠ[𝓝 t] (fun _ => 0) :=
      h.mono fun _ k => sub_eq_zero.mpr (k.1 _ hi _ hj)
    exact (((L i).gap_deriv (L j) d).congr_of_eventuallyEq e.symm).unique
      (hasDerivAt_const _ _)

open RealAlgebra RealAlgebra.Context

theorem critical_formula {A R W : Type*} [CommRing R] {D : Context A W R}
    {X : A → W → R3} {f : A → W → ℝ} (p : D.scalar f) (q : D.vector X)
    (L : α → Site R3) (T : Finset α) (x : R3) [Fintype α] :
    D.formula (fun a z => Critical L T x (f a z) (X a z)) := by
  have y := q.sub (D.vector_const (fun _ => x))
  refine formula.and ?_ (((y.dot y).eq (p.pow 2)).and (formula.not ?_))
  · simp only [ties,Set.mem_setOf_eq]
    exact formula.all fun i => (D.fixed (fun _ => i ∈ T)).imp
      (formula.all fun j => (D.fixed (fun _ => j ∈ T)).imp
        ((q.score (fun _ => L i)).eq (q.score (fun _ => L j))))
  · unfold Radial
    apply exists_space
    let B := D.next.next.next
    apply formula.and ((y.lift.lift.lift.dot D.last_space).eq p.lift.lift.lift)
    exact formula.all fun i => (B.fixed (fun _ => i ∈ T)).imp
      (formula.all fun j => (B.fixed (fun _ => j ∈ T)).imp
        ((((q.foot (fun _ => L i)).sub (q.foot (fun _ => L j))).lift.lift.lift.dot
          D.last_space).zero))

theorem avoid_finite (W : Finset ℝ) : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∉ W := by
  have g : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ r ∈ W, t ≠ r := by
    refine W.eventually_all.mpr ?_
    intro r _
    by_cases b : r = 0
    · subst r
      filter_upwards [self_mem_nhdsWithin] with t m
      exact (show 0 < t from m).ne'
    · have e : ∀ᶠ t in 𝓝 (0:ℝ), t ≠ r := isOpen_ne.mem_nhds (Ne.symm b)
      exact e.filter_mono nhdsWithin_le_nhds
  exact g.mono fun t f m => f t m rfl

theorem regular_radii [Fintype α] (L : α → Site R3) (T : Finset α) (x : R3) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ Sect L T x t, Radial L T x t y := by
  have f := finite_parameters (P:=fun (_ : Unit) => Critical L T x)
    (critical_formula (scalar_line Unit).lift.lift.lift (line _).last_space L T x)
    (fun _ _ _ _ d h => no_critical_path d h)
  obtain ⟨_,u⟩ := f
  obtain ⟨W,_,g⟩ := u ()
  filter_upwards [avoid_finite W] with t ht y m
  by_contra e
  apply ht
  apply g
  exact ⟨y,m.1,by rw [real_inner_self_eq_norm_sq,← dist_eq_norm,m.2],e⟩

end Voronoi.Arbitrary
