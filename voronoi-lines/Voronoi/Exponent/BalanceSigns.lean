import Voronoi.Exponent.Bivariate

/-!
# Sign tests for the pair of monomials at an algebraic sample
-/

namespace Voronoi.RealAlgebra.Context

open Exponent Set Finset
open scoped Classical

variable {A W R : Type*} [CommRing R] {D : Context A W R}
variable {X Y : A → W → R3} {f g : A → W → ℝ} {F G : A → W → Prop}
variable {n m q l : ℕ}

open Monomials

theorem scalar.within (c : ℝ) (p : D.scalar f) (s : D.scalar g) :
    D.formula (fun a z => Within c (f a z) (g a z)) := by
  have u := D.scalar_real c
  refine (p.pos.and (s.pos.and ((p.le (u.mul s)).and (s.le (u.mul p))))).congr ?_
  exact fun _ _ => ⟨fun ⟨x,y,b,d⟩ => ⟨x,y,b,d⟩,fun h => ⟨h.left,h.right,h.le,h.ge⟩⟩

namespace Bivar

theorem magnitude (p : Bivar A) (i : ℕ × ℕ) :
    (line A).next.scalar (mag p i) :=
  (((line A).next.scalar_const (fun a => |constant p i a|)).mul
    ((scalar_line A).lift.pow i.2)).mul ((line A).last.pow i.1)

theorem comparisons (s : Finset (Bivar A)) (b : ℝ) :
    ∃ T : Finset (Bivar A), ∀ (a) (z w),
    Agrees T ((line A).next.read a z) ((line A).next.read a w) →
    ∀ p ∈ s, ∀ i ∈ atoms p, ∀ j ∈ atoms p,
    Within b (mag p i a z) (mag p j a z) → Within b (mag p i a w) (mag p j a w) := by
  have allpairs (p : Bivar A) (i j) := scalar.within b (magnitude p i) (magnitude p j)
  unfold formula at allpairs
  choose U h using allpairs
  refine ⟨s.biUnion (fun p => (atoms p).biUnion fun i => (atoms p).biUnion (U p i)),?_⟩
  intro a z w e p hp i hi j hj
  exact (h p i j a z w (e.mono fun _ hr => mem_biUnion.mpr
    ⟨p,hp,mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨j,hj,hr⟩⟩⟩)).mp

theorem bounds (s : Finset (Bivar A)) :
    ∃ B : ℕ, ∀ p ∈ s, (atoms p).card ≤ B ∧ ∀ i ∈ atoms p, i.2 ≤ B := by
  refine ⟨s.sup (fun p => max (atoms p).card ((atoms p).sup Prod.snd)),?_⟩
  intro p hp
  exact ⟨le_sup_of_le hp (le_max_left _ _),
    fun _ hi => le_sup_of_le hp ((Finset.le_sup hi).trans (le_max_right _ _))⟩

/-- The extra sign list T is fixed before a parameter value or a particular
sample is specified. The two exponent vectors can depend on both. -/
theorem balanced_signs (s : Finset (Bivar A)) :
    ∃ (B : ℕ) (T : Finset (Bivar A)), ∀ (a : A) (t y : ℝ), 0 < t → 0 < y →
      y ∈ zeros s ((line A).read a t) →
      ∃ m n : Term, (m.i ≠ n.i ∨ m.j ≠ n.j) ∧ m.i ≤ B ∧ n.i ≤ B ∧
        ∀ x w : ℝ, Agrees T (up ((line A).read a t) y) (up ((line A).read a x) w) →
          Within (B:ℝ) (m.value x w) (n.value x w) := by
  obtain ⟨B,h⟩ := bounds s
  obtain ⟨T,test⟩ := comparisons s B
  refine ⟨B,T,?_⟩
  intro a t y pt py hit
  obtain ⟨p,hp,nz,r⟩ := mem_zeros.mp hit
  obtain ⟨i,hi,j,hj,d,w⟩ := balanced p a pt py nz r (h p hp).1
  obtain ⟨vi,ci⟩ := mem_filter.mp hi
  obtain ⟨vj,cj⟩ := mem_filter.mp hj
  refine ⟨⟨|constant p i a|,abs_pos.mpr ci,i.2,i.1⟩,
    ⟨|constant p j a|,abs_pos.mpr cj,j.2,j.1⟩,?_,(h p hp).2 i vi,(h p hp).2 j vj,
    fun x z c => test a (t,y) (x,z) c p hp i vi j vj w⟩
  exact or_iff_not_imp_left.mpr fun eq h => d (Prod.ext h (not_not.mp eq))

end Bivar

end Voronoi.RealAlgebra.Context
