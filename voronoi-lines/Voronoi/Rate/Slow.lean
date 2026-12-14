import Voronoi.Rate.Oscillation

/-!
# The variation of a bounded single-valued relation
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


namespace Tower

variable {G : Type 1} {b : G → ℕ} {F : G → ℝ → ℝ → Prop}
variable {K : ℝ}

/-- The count of exceptional cuts depends polynomially on the number of input
constraints and is independent of the requested precision. The excluded
factor at each cut is polynomial in the reciprocal precision. -/
theorem uniform.slow
    (h : axis.next.uniform b (fun g w => F g w.1 w.2))
    (kn : 1 ≤ K) (bound : ∀ g t y, F g t y → |y| ≤ K)
    (uniq : ∀ g t x y, F g t x → F g t y → x = y) :
    ∃ k l : ℕ, ∀ (p : ℝ), 2 ≤ p → ∀ g, ∃ C : Finset ℝ, C.card ≤ (b g+2)^l ∧
      ∀ u v, 0 < u → Safe C (p^k) u v →
        ∀ x ∈ Icc u v, ∀ r, F g x r →
          ∀ y ∈ Icc u v, ∃ z, F g y z ∧ |r-z| < 1 / p := by
  obtain ⟨A,s,n,w⟩ := h
  obtain ⟨l,cuts⟩ := algebraic s (probes s) n
  obtain ⟨k,m,slow⟩ := Bands.quiet_list (probes s) kn
  refine ⟨k,l+(n+(n+n)+m)+1,fun p pp g => ?_⟩
  have hp : 1 ≤ p := by linarith
  obtain ⟨I,_,_,a,size,d⟩ := w g
  obtain ⟨C,c,f⟩ := cuts (by omega) size a
  let J := I × I × I
  choose D count good using fun j : J => slow p pp (data3 a j)
  let U := univ.biUnion D
  have ucount : U.card ≤ (b g+2)^(n+(n+n)+m) := by
    refine card_biUnion_le.trans ((sum_le_sum (g:=fun _ => m) (fun i _ => count i)).trans ?_)
    rw [sum_const,card_univ,smul_eq_mul,pow_add,pow_add,pow_add]
    simp only [J,Fintype.card_prod]
    exact Nat.mul_le_mul (Nat.mul_le_mul size (Nat.mul_le_mul size size))
      (power_const _ (by omega))
  refine ⟨C ∪ U,Finset.card_union_le _ _ |>.trans ?_,?_⟩
  · have one : 0 < b g+2 := by omega
    have le := c.trans (Nat.pow_le_pow_right one (Nat.le_add_right _ (n+(n+n)+m)))
    have le' := ucount.trans (Nat.pow_le_pow_right one (Nat.le_add_left _ l))
    rw [pow_succ]
    exact (by omega : C.card+U.card ≤ (b g+2)^(l+(n+(n+n)+m))*2).trans
      (Nat.mul_le_mul_left _ (by omega))
  intro u v pu safe x hx r fr y hy
  have m := safe.clear pu (one_le_pow₀ hp)
  obtain ⟨e,z,hit,_,Y,cont,step⟩ := f (u:=u) (v:=v) (fun t ht mem =>
    m t ht (mem_union_left _ mem)) x hx r
  have holds (t) (ht : t ∈ Icc u v) : F g t (Y t) :=
    (d (x,r) (t,Y t) (step t ht).1).mp fr
  have off : Safe (D e) (p^k) u v :=
    safe.mono (fun _ hw => mem_union_right _ (mem_biUnion.mpr ⟨e,mem_univ _,hw⟩)) le_rfl
  obtain ⟨P,hP,nz,root⟩ := mem_zeros.mp hit
  have quiet := good e u v pu off P hP Y cont
    (fun t ht => bound g t _ (holds t ht)) ⟨x,nz⟩
    (fun t ht => (((step _ ht).2 P hP).zero).mp root)
  refine ⟨Y y,holds y hy,?_⟩
  rw [uniq _ _ _ _ fr (holds _ hx)]
  exact quiet x hx y hy

end Tower


end Voronoi.Rate
