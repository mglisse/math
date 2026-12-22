import Voronoi.Flips.Count
import Voronoi.Moving.Count

/-!
# A double-logarithmic bound for affine kinetic Delaunay flips

The four labels of a flip can recur at most four times. After
compressing space horizontally and making an infinitesimal skew
perturbation, each selected quartet has a contact at distance
at least half the contact diameter from another supporting line.
-/

namespace Voronoi
open Kinetic Moving Flips Set
open scoped Classical

/-- Count transverse empty cocircularities by center and time.
Several events can occur at one time. The constant and the power
are independent of the positions, velocities and separation. -/
theorem kinetic_delaunay_double_log :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ n : ℕ, 1 ≤ n → ∀ a b : Fin n → EuclideanSpace ℝ (Fin 2),
    let E := {x : ℝ × EuclideanSpace ℝ (Fin 2) |
      FlipAt (fun i s => a i + s • b i) x.1 x.2}
    E.Finite ∧ (E.ncard : ℝ) ≤ C * (n:ℝ)^2 *
      (1 + Real.log (1 + Real.log (n:ℝ)))^k := by
  obtain ⟨C,k,p,u⟩ := Breadth.count (show 0 < (1:ℝ)/2 by norm_num)
  refine ⟨4*C,k,by positivity,?_⟩
  intro n hn a b E
  let bound := 4*C * (n:ℝ)^2 * (1 + Real.log (1 + Real.log (n:ℝ)))^k
  have B (T : Finset (ℝ × Plane)) (s : (T : Set _) ⊆ E) : (T.card : ℝ) ≤ bound := by
    have H (x : T) : FlipAt (atTime (rep a b)) x.val.1 x.val.2 := by
      rw [rep_eq]
      exact s x.property
    choose f w using fun x : T => Flips.mark (H x)
    obtain ⟨L,sk,g⟩ := Flips.simultaneous f w
    have U := u (by simpa using hn : 1 ≤ Fintype.card (Fin n)) L sk 2 (by decide)
      le_rfl _ g
    have D := Exponent.Count.support_bound (M:=Finset.univ.image f)
      (V:=Finset.univ) (fun _ _ => Finset.subset_univ _)
    rw [Fintype.card_fin] at U
    rw [Finset.card_univ,Fintype.card_fin] at D
    have h := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
    have m := Real.log_nonneg (show 1 ≤ 1 + Real.log (n:ℝ) by linarith)
    have t : (T.card:ℝ) ≤ 4*((Finset.univ.image f).card:ℝ) := by
      exact_mod_cast Flips.times f w
    have r : ((Exponent.Count.support (Finset.univ.image f)).card:ℝ) ≤ (n:ℝ)^2 := by
      exact_mod_cast D
    dsimp [bound]
    rw [mul_assoc (4:ℝ),mul_assoc (4:ℝ)]
    exact t.trans (mul_le_mul_of_nonneg_left (U.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r p.le) (by positivity)))
      (by norm_num))
  have f : E.Finite := by
    by_contra e
    obtain ⟨N,g⟩ := exists_nat_gt bound
    obtain ⟨T,s,d⟩ := Set.Infinite.exists_subset_card_eq e N
    exact g.not_ge (d ▸ B T s)
  refine ⟨f,?_⟩
  have q := B f.toFinset (by simp)
  rwa [← Set.ncard_coe_finset,Set.Finite.coe_toFinset] at q

end Voronoi
