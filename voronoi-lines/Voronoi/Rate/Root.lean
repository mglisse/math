import Voronoi.Rate.Line
import Voronoi.Exponent.BalancedChoice

/-!
# The selected coordinate satisfies a fixed polynomial on the whole interval
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


namespace Tower

open Context

abbrev Three (A : Type 1) := A × A × A

noncomputable def probes (s : Finset (Bivar A)) : Finset (Bivar (Three A)) :=
  samples (insert Polynomial.X (axis.listed s))

/-- The extra tests T can prescribe monomial comparisons, a polynomial
equation at the selected coordinate, or both. -/
theorem algebraic (s : Finset (Bivar A)) (T : Finset (Bivar (Three A))) (k : ℕ) :
    ∃ l : ℕ, ∀ {I : Type} [Fintype I] [Nonempty I] {n : ℕ}, 2 ≤ n →
      Fintype.card I ≤ n^k → ∀ p : I → A, ∃ C : Finset ℝ, C.card ≤ n^l ∧
      ∀ ⦃u v : ℝ⦄, (∀ t ∈ Icc u v, t ∉ C) → ∀ x ∈ Icc u v, ∀ r : ℝ,
      ∃ (e : I × I × I) (y : ℝ), y ∈ zeros (probes s) ((line _).read (data3 p e) x) ∧
        (0 < r → 0 < y) ∧ ∃ Y : ℝ → ℝ, ContinuousOn Y (Icc u v) ∧
        ∀ w ∈ Icc u v, (∀ i, axis.next.same s (p i) (x,r) (w,Y w)) ∧
          axis.next.same T (data3 p e) (x,y) (w,Y w) := by
  let S : Finset (Bivar (Three A)) := insert Polynomial.X (axis.listed s)
  obtain ⟨U,ctrl⟩ := control_algebraic S T
  obtain ⟨l,cuts⟩ := axis_list (axis.basis s ∪ U) (k+(k+k))
  refine ⟨l,?_⟩
  intro I _ _ n h z p
  have b : Fintype.card (I × I × I) ≤ n^(k+(k+k)) := by
    rw [Fintype.card_prod,Fintype.card_prod,pow_add,pow_add]
    exact Nat.mul_le_mul z (Nat.mul_le_mul z z)
  obtain ⟨C,m,g⟩ := cuts h b (data3 p)
  refine ⟨C,m,?_⟩
  intro u v clear x hx r
  have avail (w) (hw : w ∈ Icc u v) : axis.ready s p x w :=
    fun e => Agrees.left (g clear x hx w hw e)
  obtain ⟨i,j,f⟩ := axis.controlling s p x r
  let e := (i,j,j)
  obtain ⟨y,hit,t,Y,cont,step⟩ := ctrl (varies_line (data3 p e) (Icc u v))
    (σ:=(line _).read (data3 p e) x) (fun w hw => fun q hq => g clear x hx w hw e q
      (by simp only [Finset.mem_union]; exact .inr hq)) r
  refine ⟨e,y,hit,?_,Y,cont,?_⟩
  · have a := (t X (mem_insert_self _ _)).pos
    rw [up_X,up_X] at a
    exact a.mp
  intro w hw
  have a := (axis.next.triple_iff (a:=p i) (b:=p j) (c:=p j) (w:=(x,r)) (v:=(w,Y w))
    (enrich s)).mp ((step w hw).1.mono (by
      intro q hq
      simp only [S,Finset.mem_insert]
      exact .inr hq))
  exact ⟨fun i => Agrees.mono (f.extend (avail w hw) a.1 a.2.1 i)
    (enrich_contains _),(step w hw).2⟩

end Tower

end Voronoi.Rate
