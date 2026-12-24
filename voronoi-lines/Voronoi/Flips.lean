import Voronoi.Ranges.Breadth
import Voronoi.Flips.Count
import Voronoi.Moving.Count

/-!
# An iterated logarithm for affine kinetic Delaunay flips

The four labels of a flip can recur at most four times. After
compressing space horizontally and making an infinitesimal skew
perturbation, each selected quartet has a contact at distance
at least half the contact diameter from another supporting line.
-/

namespace Voronoi
open Kinetic Moving Flips Set Exponent Exponent.Nearest Arbitrary
open scoped Classical

theorem Flips.by_breadth {C : ℝ} (p : 0 < C) (G : ℕ → ℝ)
    (nonneg : ∀ n, 1 ≤ n → 0 ≤ G n)
    (u : ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α →
      ∀ (L : α → Site R3), Skew L → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      ∀ A : Finset (Finset α), (∀ i ∈ A, Breadth.Eligible L (1/2) k i) →
        (A.card : ℝ) ≤ C * (Count.support A).card * G (Fintype.card α)) :
    ∀ n : ℕ, 1 ≤ n → ∀ a b : Fin n → EuclideanSpace ℝ (Fin 2),
    let E := {x : ℝ × EuclideanSpace ℝ (Fin 2) |
      FlipAt (fun i s => a i + s • b i) x.1 x.2}
    E.Finite ∧ (E.ncard : ℝ) ≤ 4*C * (n:ℝ)^2 * G n := by
  intro n hn a b E
  let bound := 4*C * (n:ℝ)^2 * G n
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
    have t : (T.card:ℝ) ≤ 4*((Finset.univ.image f).card:ℝ) := by
      exact_mod_cast Flips.times f w
    have r : ((Exponent.Count.support (Finset.univ.image f)).card:ℝ) ≤ (n:ℝ)^2 := by
      exact_mod_cast D
    dsimp [bound]
    rw [mul_assoc (4:ℝ),mul_assoc (4:ℝ)]
    exact t.trans (mul_le_mul_of_nonneg_left (U.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r p.le) (nonneg n hn)))
      (by norm_num))
  have f : E.Finite := by
    by_contra e
    obtain ⟨N,g⟩ := exists_nat_gt bound
    obtain ⟨T,s,d⟩ := Set.Infinite.exists_subset_card_eq e N
    exact g.not_ge (d ▸ B T s)
  refine ⟨f,?_⟩
  have q := B f.toFinset (by simp)
  rwa [← Set.ncard_coe_finset,Set.Finite.coe_toFinset] at q

/-- For every fixed iteration depth, count transverse empty
cocircularities by center and time. The constant is uniform in
the trajectories. Multiple centers at one time are allowed. -/
theorem kinetic_delaunay_iterated (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, 1 ≤ n → ∀ a b : Fin n → EuclideanSpace ℝ (Fin 2),
    let E := {x : ℝ × EuclideanSpace ℝ (Fin 2) |
      FlipAt (fun i s => a i + s • b i) x.1 x.2}
    E.Finite ∧ (E.ncard : ℝ) ≤ C * (n:ℝ)^2 * lineLog r n := by
  obtain ⟨C,p,u⟩ := Ranges.breadth r (show 0 < (1:ℝ)/2 by norm_num)
  exact ⟨4*C,by positivity,Flips.by_breadth p (lineLog r)
    (fun n _ => (by norm_num : (0:ℝ) ≤ 2).trans (Ranges.real_min r n)) u⟩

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
  apply Flips.by_breadth p (fun n => (1 + Real.log (1 + Real.log (n:ℝ)))^k) _ u
  intro n hn
  have h := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
  have m := Real.log_nonneg (show 1 ≤ 1 + Real.log (n:ℝ) by linarith)
  positivity

end Voronoi
