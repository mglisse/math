import Voronoi.Loans.Jump

/-!
# Two branch points with a controlled difference of levels
-/

namespace Voronoi.Loans

open Finset Branches Depths
open scoped Classical
noncomputable section

variable {γ : Type} [PartialOrder γ] [Fintype γ]
variable {A V U : Finset γ} {j : γ → ℤ} {F n : ℕ} {a b c d r f g : γ → γ}
variable {v w x y u : γ} {G : ℤ}

/-- A new record gives a lowest common ancestor on the path from the
old record, strictly above the former cell. -/
theorem bend (τ : Tree γ F) (e : v ≤ w) (h : w ≤ x) (m : x ∈ A)
    (diff : trace A w ≠ trace A v) :
    ∃ u ∈ forks A, v ≤ u ∧ u < w := by
  obtain ⟨y,a,b⟩ := not_subset.mp (show ¬ trace A v ⊆ trace A w from
    fun s => diff (Subset.antisymm (shrink A e) s))
  obtain ⟨k,t⟩ := mem_filter.mp a
  obtain ⟨u,l⟩ := τ.lowest x y
  refine ⟨u,mem_filter.mpr ⟨mem_univ _,x,m,y,k,l⟩,l.2.2 v (e.trans h) t,?_⟩
  have n : ¬ w ≤ u := fun z => b (mem_filter.mpr ⟨k,z.trans l.2.1⟩)
  exact lt_of_le_not_ge ((τ.chain l.1 h).resolve_right n) n

/-- Only three gaps between levels are needed in the packing argument.
In the geometric application G is a power of two within a factor two
of half the logarithm of the diameter to width ratio. -/
structure Gaps (j : γ → ℤ) (G : ℤ) (a b c d : γ → γ) (v : γ) : Prop where
  gap : j (b v) + 2 * G ≤ j (c v)
  near : j (d v) ≤ j (a v) + 103 * G
  large : j (b v) + 120 * G ≤ j v

omit [Fintype γ] in
theorem aligned (τ : Tree γ F) (z : StrictAnti j) (h : x ≤ v) (l : y ≤ v) (e : j y ≤ j x) :
    x ≤ y := (τ.chain h l).elim id (fun m => le_of_eq (m.eq_of_not_lt
      (fun p => (z p).not_ge e)).symm)

omit [Fintype γ] in
theorem separated (τ : Tree γ F) (z : StrictAnti j) (p : Jump V r c d)
    (q : Jump V r b c) (l : Jump V r a b)
    (i : v ∈ V) (k : w ∈ V)
    (s : Gaps j G a b c d v) (t : Gaps j G a b c d w)
    (m : b v ≤ x) (e : x < a v) (n : b w ≤ y) (d' : y < a w)
    (dist : Close j (2*G) x y) : v = w := by
  obtain ⟨u,xu,yu,ex,ey⟩ := dist
  have i₁ := z.antitone m
  have i₂ := z.antitone n
  have i₃ := z.antitone xu
  have i₄ := z.antitone yu
  have xv := e.le.trans (l.low v i)
  have yw := d'.le.trans (l.low w k)
  have vr := xu.trans xv
  have wr := yu.trans yw
  have c₁ := aligned τ z (v:=r v) ((q.mid v i).trans (q.low v i)) vr
    (by have := s.gap; omega)
  have c₂ := aligned τ z (v:=r w) ((q.mid w k).trans (q.low w k)) wr
    (by have := t.gap; omega)
  have vw := c₁.trans wr
  have wv := c₂.trans vr
  have a₁ := z e
  have a₂ := z d'
  rcases τ.chain ((p.high v i).trans ((p.mid v i).trans vw)) (p.full k) with l'|l'
  · refine l'.eq_or_lt.resolve_right fun e' => ?_
    have := z.antitone (p.step w k v i e' vw wv)
    have := s.near
    have := t.large
    omega
  · refine (l'.eq_or_lt.resolve_right fun e' => ?_).symm
    have := z.antitone (p.step v i w k e' wv vw)
    have := t.near
    have := s.large
    omega

end
end Voronoi.Loans
