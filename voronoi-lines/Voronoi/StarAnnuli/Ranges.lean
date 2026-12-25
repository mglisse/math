import Voronoi.StarAnnuli.Readings

/-!
# Comparisons between selected readings on neighboring edges
-/

namespace Voronoi.StarAnnuli

open Finset Exponent Exponent.Count Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {n m b J D : ℕ} {Z β : Type} {E F : Finset Z} {V : Bool → Z → β} {e z : Z}
variable {a : Bool} {i j : Fin n} {K : ℝ} {w : Fin n → Z → ℝ}

variable {k l : Fin n} {f : Fin b → Fin n}

def gap (w : Fin n → Z → ℝ) (e : Z) (i j : Fin n) := dist (w i e) (w j e)

/-- An edge and its neighbors use the same indices. The reference
reading is the one at l. The auxiliary reading at k bounds the
spread of all neighboring reference readings. -/
structure Ranges (w : Fin n → Z → ℝ) (V : Bool → Z → β) (E : Finset Z)
    (e : Z) (K : ℝ) (l k : Fin n) (f : Fin b → Fin n) : Prop where
  diff : l < k
  pos : ∀ i, 0 < gap w e (f i) l
  small : ∀ z ∈ star V E e, ∀ i, K*(w l z-w k e) ≤ gap w e (f i) l
  later : ∀ z ∈ star V E e, ∀ i j, i < j → K*gap w e (f i) l ≤ gap w z (f j) l

theorem Ranges.sub (h : Ranges w V E e K l k f) (s : F ⊆ E) :
    Ranges w V F e K l k f :=
  have t : star V F e ⊆ star V E e := filter_subset_filter _ s
  ⟨h.diff,h.pos,fun _ m => h.small _ (t m),fun _ m => h.later _ (t m)⟩

abbrev Pattern (m b : ℕ) := Fin m × (Fin b → Fin m)

/-- Make the choice independently on each star. Only the indices
will be retained, so the real scales need never be synchronized. -/
theorem select (h : Falls V E w) (t : e ∈ E) (p : 4*Breadth.amount D b ≤ n)
    (r : 1 ≤ K) (pack : Packing ℝ (4*K) D) :
    ∃ c : Pattern (Breadth.amount D b) b,
      Ranges w V E e K (first p c.1) (last p c.1) (first p ∘ c.2) := by
  have pos := zero_lt_one.trans_le r
  obtain ⟨y,_,d,_,_,⟨l,_,u⟩,q⟩ := (down h t p).select
    (by positivity : 0 < 4*K) pack (k:=b) (by simp)
  choose g _ a using q
  have c (z) (m : z ∈ star V E e) : dist (w (first p l) z) y ≤ d.core :=
    u _ (mem_first m p l)
  have bar (z) (m : z ∈ star V E e) (i : Fin b) :
      d.lo i/2 ≤ gap w z (first p (g i)) (first p l) ∧
        gap w z (first p (g i)) (first p l) ≤ 2*d.hi i := by
    have low := d.near i
    have sm : 2*d.core ≤ d.lo i := by
      linarith only [low,mul_le_mul_of_nonneg_right r d.core_pos.le,d.core_pos]
    obtain ⟨v,j⟩ := a i _ (mem_first m p (g i))
    unfold gap
    refine ⟨?_,?_⟩
    · linarith only [v,c z m,sm,dist_triangle (w (first p (g i)) z) (w (first p l) z) y]
    linarith only [j,c z m,sm,d.valid i,
      dist_triangle_right (w (first p (g i)) z) (w (first p l) z) y,d.core_pos]
  refine ⟨(l,g),lt_last p l,fun i => (half_pos (d.lo_pos i)).trans_le (bar e (own t) i).1,?_,?_⟩
  · intro z m i
    have v := u _ (mem_last (own t) p l)
    have j := (dist_triangle_right _ _ y).trans (add_le_add (c z m) v)
    rw [Real.dist_eq] at j
    apply le_trans _ (bar e (own t) i).1
    change K*(w (first p l) z-w (last p l) e) ≤ _
    linarith only [mul_le_mul_of_nonneg_left ((le_abs_self _).trans j) pos.le,d.near i]
  intro z m i j lt
  exact (mul_le_mul_of_nonneg_left (bar e (own t) i).2 pos.le).trans
    ((show K*(2*d.hi i) ≤ d.lo j/2 by linarith only [d.gaps lt]).trans (bar z m j).1)

end
end Voronoi.StarAnnuli
