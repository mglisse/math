import Voronoi.Rate.Paths

/-!
# Polynomially many cuts for sign tests and continuous choice
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


namespace Tower

variable {G : Type 1} {b : G → ℕ} {P : G → ℝ → Prop}

theorem axis_list (s : Finset (axis.R A)) (k : ℕ) :
    ∃ l : ℕ, ∀ {I : Type} [Fintype I] {n : ℕ}, 2 ≤ n → Fintype.card I ≤ n^k →
      ∀ p : I → A, ∃ C : Finset ℝ, C.card ≤ n^l ∧ ∀ ⦃u v : ℝ⦄, (∀ t ∈ Icc u v, t ∉ C) →
        ∀ x ∈ Icc u v, ∀ y ∈ Icc u v, ∀ i, axis.same s (p i) x y := by
  obtain ⟨m,c⟩ := Context.uniform_line s
  refine ⟨k+m,?_⟩
  intro I _ n h z p
  choose C size good using fun i => c (p i)
  refine ⟨univ.biUnion C,Finset.card_biUnion_le.trans ?_,?_⟩
  · have a := Finset.sum_le_sum (s:=univ) (g:=fun _ => m) (fun i _ => size i)
    simp only [sum_const,card_univ,smul_eq_mul] at a
    rw [pow_add]
    exact a.trans (Nat.mul_le_mul z (power_const _ h))
  · intro u v clear x hx y hy i
    exact good i (fun t ht tmem => clear t ht (Finset.mem_biUnion.mpr
      ⟨i,mem_univ _,tmem⟩)) x hx y hy

theorem uniform.cuts (h : axis.uniform b P) :
    ∃ l : ℕ, ∀ g, ∃ C : Finset ℝ, C.card ≤ (b g+2)^l ∧ Context.ConstantOff (P g) C := by
  obtain ⟨A,s,k,r⟩ := h
  obtain ⟨l,c⟩ := axis_list s k
  refine ⟨l,fun g => ?_⟩
  obtain ⟨I,_,_,p,size,d⟩ := r g
  obtain ⟨C,m,z⟩ := c (by omega) size p
  exact ⟨C,m,fun _ _ clear x hx y hy => (d x y (z clear x hx y hy)).mp⟩

theorem choices (s : Finset (axis.R A)[X]) (k : ℕ) :
    ∃ l : ℕ, ∀ {I : Type} [Fintype I] {n : ℕ}, 2 ≤ n → Fintype.card I ≤ n^k →
      ∀ p : I → A, ∃ C : Finset ℝ, C.card ≤ n^l ∧ ∀ ⦃u v : ℝ⦄, (∀ t ∈ Icc u v, t ∉ C) →
        ∀ x ∈ Icc u v, ∀ y ∈ Icc u v, axis.ready s p x y := by
  obtain ⟨l,c⟩ := axis_list (axis.basis s) (k+(k+k))
  refine ⟨l,?_⟩
  intro I _ n h z p
  have b : Fintype.card (I × I × I) ≤ n^(k+(k+k)) := by
    rw [Fintype.card_prod,Fintype.card_prod,pow_add,pow_add]
    exact Nat.mul_le_mul z (Nat.mul_le_mul z z)
  exact c h b (data3 p)

theorem uniform.choice {F : G → ℝ → ℝ → Prop}
    (h : axis.next.uniform b (fun g w => F g w.1 w.2)) :
    ∃ l : ℕ, ∀ g, ∃ C : Finset ℝ, C.card ≤ (b g+2)^l ∧ Context.ChoiceOff (F g) C := by
  obtain ⟨A,s,k,r⟩ := h
  obtain ⟨l,c⟩ := choices s k
  refine ⟨l,fun g => ?_⟩
  obtain ⟨I,_,_,p,size,d⟩ := r g
  obtain ⟨C,m,z⟩ := c (by omega) size p
  refine ⟨C,m,?_⟩
  rintro u v clear ⟨x,hx,y,f⟩
  obtain ⟨Y,cont,step⟩ := section_on (z clear x hx) y
  exact ⟨Y,cont,fun t ht => (d (x,y) (t,Y t)
    (fun i => Agrees.mono (step _ ht i) (enrich_contains s))).mp f⟩

end Tower

end Voronoi.Rate
