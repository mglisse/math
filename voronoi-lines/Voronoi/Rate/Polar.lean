import Voronoi.Rate.High

/-!
# Forward transfer for a mixed witness in polar coordinates
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


open Context Exponent Exponent.Nearest

namespace Forward

variable {q l : ℕ} {S : Sample R3} {G : TestGraph S q} {N : R3}
variable {K H p ξ u v : ℝ}

def polar (a : Data) (t : ℝ) (Y : R3) :=
  ∃ (X : R3) (z : ℝ), Mixed.Polar a.2.N X Y t a.2.H z ∧
    2*a.2.c ≤ z ∧ z ≤ a.2.K/2 ∧ Mixed.Win a.2.A a.2.B a.2.i a.2.j X

theorem polar_formula : Family Sigma.fst polar := by
  intro W _ D s Z st w
  unfold polar
  apply Tower.uniform.exists_space
  apply Tower.uniform.some_real
  let V := (D.ctx Data).next.next.next.next
  have x := (D.ctx Data).last_space.lift
  have z := (D.ctx Data).next.next.next.last
  have m := x.polar w.lift.lift.lift.lift st.lift.lift.lift.lift z
    (fun a => a.2.N) (fun a => a.2.H)
  let U := D.next.next.next.next
  exact (U.basic _ m).and ((U.basic _ ((V.scalar_const (fun a => 2*a.2.c)).le z)).and
    ((U.basic _ (z.le (V.scalar_const (fun a => a.2.K/2)))).and (data_win U x)))

theorem polar_bounded (a : Data) (t : ℝ) : Bornology.IsBounded {Y | polar a t Y} := by
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1,?_⟩
  rintro Y ⟨_,_,pt,_⟩
  simpa only [Metric.mem_closedBall,dist_zero_right] using pt.dir.le

theorem polar_forward :
    ∃ k l : ℕ, ∀ (p : ℝ), 2 ≤ p → ∀ a : Data, 9/p ≤ a.2.δ →
      ∃ C : Finset ℝ, C.card ≤ (a.1+2)^l ∧ ∀ u v, 0 < u → Safe C (p^k) u (2*v) →
        Transfers (polar a) (fun _ : Unit => id) a.2.δ u v :=
  polar_formula.forward (O:=fun _ _ => id) (by intro W _ D X x i; exact x) le_rfl
    (fun a => a.2.δ) (fun _ _ => continuous_id) polar_bounded
    (by rintro _ _ _ ⟨_,_,r,_⟩ _; exact r.dir.le)

end Forward


end Voronoi.Rate
