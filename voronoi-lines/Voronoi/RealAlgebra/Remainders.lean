import Voronoi.RealAlgebra.Coefficients

/-!
# Pseudo-remainders at roots of another polynomial

Terms are cancelled by multiplication, never by division in the
coefficient ring. All possible degree drops are included.
-/

namespace Voronoi.RealAlgebra

open Polynomial Finset Filter Set
open scoped Classical Topology

variable {R : Type*} [CommRing R] {p q : R[X]} {s t : Finset R[X]}
variable {σ τ : R →+* ℝ} {a b c d x y z u v : ℝ} {n m : ℕ}

theorem cancel_value (le : q.natDegree ≤ p.natDegree) (root : up σ x q = 0) :
    up σ x (q.cancelLeads p) = σ q.leadingCoeff * up σ x p := by
  rw [cancelLeads,Nat.sub_eq_zero_of_le le,pow_zero,mul_one,map_sub,map_mul,map_mul,
    up_C,root,mul_zero,sub_zero]

theorem pseudo (p q : R[X]) (pos : 0 < q.natDegree) :
    ∃ r : R[X], r.natDegree < q.natDegree ∧
      ∀ ⦃σ τ : R →+* ℝ⦄, Coeffs q σ τ → σ q.leadingCoeff ≠ 0 →
      ∀ ⦃x y : ℝ⦄, up σ x q = 0 → up τ y q = 0 →
      Same (up σ x r) (up τ y r) → Same (up σ x p) (up τ y p) := by
  induction p using WellFounded.induction (measure (fun p : R[X] => p.natDegree)).wf with
  | h p ih =>
    rcases lt_or_ge p.natDegree q.natDegree with lt|le
    · exact ⟨p,lt,fun _ _ _ _ _ _ _ _ h => h⟩
    obtain ⟨r,deg,w⟩ := ih (q.cancelLeads p)
      (natDegree_cancelLeads_lt_of_natDegree_le_natDegree le (pos.trans_le le))
    refine ⟨r,deg,?_⟩
    intro σ τ c ne x y a b h
    have d := w c ne a b h
    rw [cancel_value le a,cancel_value le b] at d
    exact (c q.natDegree).cancel ne d

theorem Coeffs.erase (h : Coeffs p σ τ) : Coeffs p.eraseLead σ τ := by
  intro k
  rw [eraseLead_coeff]
  split
  · rw [map_zero,map_zero]
  · exact h k

theorem erase_map (h : σ p.leadingCoeff = 0) : p.eraseLead.map σ = p.map σ := by
  have eq := congrArg (fun r : R[X] => r.map σ) p.eraseLead_add_C_mul_X_pow
  simpa only [Polynomial.map_add,Polynomial.map_mul,map_C,h,map_zero,zero_mul,add_zero] using eq

theorem degree_positive (nz : p.map σ ≠ 0) (e : up σ x p = 0) :
    0 < (p.map σ).natDegree := by
  by_contra! h
  have f := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
  rw [at_real,f,eval_C] at e
  exact nz (by rw [f,e,map_zero])

/-- The extra tests for a root of q all have degree below that of q. -/
theorem remainders (p q : R[X]) :
    ∃ U : Finset R[X], (∀ r ∈ U, r.natDegree < q.natDegree) ∧
      ∀ ⦃σ τ : R →+* ℝ⦄, Coeffs q σ τ → q.map σ ≠ 0 →
      ∀ ⦃x y : ℝ⦄, up σ x q = 0 → up τ y q = 0 →
      Agrees U (up σ x) (up τ y) → Same (up σ x p) (up τ y p) := by
  induction q using WellFounded.induction (measure (fun q : R[X] => q.natDegree)).wf with
  | h q ih =>
    by_cases pos : 0 < q.natDegree
    · have lt : q.eraseLead.natDegree < q.natDegree := by
        rcases q.eraseLead_natDegree_lt_or_eraseLead_eq_zero with l|e
        · exact l
        · rwa [e,natDegree_zero]
      obtain ⟨U,deg,test⟩ := ih _ lt
      obtain ⟨r,small,full⟩ := pseudo p q pos
      refine ⟨insert r U,?_,?_⟩
      · intro w hw
        rcases mem_insert.mp hw with rfl|m
        · exact small
        · exact (deg w m).trans lt
      intro σ τ c nz x y a b g
      by_cases z : σ q.leadingCoeff = 0
      · have z' := (c q.natDegree).zero.mp z
        have v := erase_map z
        have w := erase_map (p:=q) z'
        exact test c.erase (by rwa [v]) (by rw [at_real,v]; exact a)
          (by rw [at_real,w]; exact b) (g.mono (subset_insert _ _))
      · exact full c z a b (g r (mem_insert_self _ _))
    · refine ⟨∅,by simp,?_⟩
      intro σ τ c nz x y a
      exact (pos ((degree_positive nz a).trans_le natDegree_map_le)).elim

end Voronoi.RealAlgebra
