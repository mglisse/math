import Voronoi.BroadRows.Samples
import Voronoi.Tier.Final
import Voronoi.Flips

/-!
# A uniform count for affine kinetic Delaunay flips

The horizontal compression used in Flips guarantees a distant
contact. Thus a direct count is available even for quartets.
-/

namespace Voronoi
open Kinetic Exponent Exponent.Budget Tier
open scoped Classical

theorem kinetic_delaunay_single_rate :
    ∃ f : ℕ → ℕ, Rate .height 1 f ∧
    ∀ n : ℕ, 1 ≤ n → ∀ a b : Fin n → EuclideanSpace ℝ (Fin 2),
    let E := {x : ℝ × EuclideanSpace ℝ (Fin 2) |
      FlipAt (fun i s => a i + s • b i) x.1 x.2}
    E.Finite ∧ E.ncard ≤ n^2 * f n := by
  obtain ⟨f,s,t⟩ := BroadRows.samples none (show 0 < (1:ℝ)/2 by norm_num)
  have size : Room levels :=
    ((Room.var.power (.const 4)).add (.const 1)).mono
      (fun _ => Nat.succ_le_succ (Nat.log_le_self ..))
  refine ⟨_,(Rate.const 4).mul ((Rate.const 256).mul (s.input size)),?_⟩
  intro n hn a b E
  obtain ⟨w,h⟩ := Flips.by_breadth (by norm_num : (0:ℝ) < 1)
    (fun m => (256:ℝ)*f (levels m)) (fun _ _ => by positivity) (by
      intro α _ _ r L sk k pk cap A u
      rw [one_mul,mul_comm]
      dsimp only
      exact_mod_cast Breadth.pay (f:=f) t r L sk k pk cap A u) n hn a b
  refine ⟨w,?_⟩
  have v : E.ncard ≤ 4*1*n^2*(256*f (levels n)) := by exact_mod_cast h
  exact v.trans ((by ring : 4*1*n^2*(256*f (levels n)) = n^2*(4*(256*f (levels n)))).le)

/-- A single exponential of a polynomial in the tower height. -/
theorem kinetic_delaunay_single_exp :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ a b : Fin n → EuclideanSpace ℝ (Fin 2),
    let E := {x : ℝ × EuclideanSpace ℝ (Fin 2) |
      FlipAt (fun i s => a i + s • b i) x.1 x.2}
    E.Finite ∧ E.ncard ≤ n^2 * 2^((Towers.logStar n+2)^C) := by
  obtain ⟨f,s,t⟩ := kinetic_delaunay_single_rate
  obtain ⟨C,p⟩ := LocalCosts.single s
  refine ⟨C,?_⟩
  intro n hn a b E
  obtain ⟨e,z⟩ := t n hn a b
  exact ⟨e,z.trans (Nat.mul_le_mul_left _ (p n))⟩

theorem kinetic_delaunay_rate :
    ∃ f : ℕ → ℕ, Rate .height 2 f ∧
    ∀ n : ℕ, 1 ≤ n → ∀ a b : Fin n → EuclideanSpace ℝ (Fin 2),
    let E := {x : ℝ × EuclideanSpace ℝ (Fin 2) |
      FlipAt (fun i s => a i + s • b i) x.1 x.2}
    E.Finite ∧ E.ncard ≤ n^2 * f n := by
  obtain ⟨f,s,t⟩ := kinetic_delaunay_single_rate
  exact ⟨f,s.rise,t⟩

/-- Two exponentials of a polynomial in the tower height. -/
theorem kinetic_delaunay_two_exp :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ a b : Fin n → EuclideanSpace ℝ (Fin 2),
    let E := {x : ℝ × EuclideanSpace ℝ (Fin 2) |
      FlipAt (fun i s => a i + s • b i) x.1 x.2}
    E.Finite ∧ E.ncard ≤ n^2 * 2^2^((Towers.logStar n+2)^C) := by
  obtain ⟨f,s,t⟩ := kinetic_delaunay_rate
  obtain ⟨C,p⟩ := s.two
  refine ⟨C,?_⟩
  intro n hn a b E
  obtain ⟨e,z⟩ := t n hn a b
  exact ⟨e,z.trans (Nat.mul_le_mul_left _ (p n))⟩

/-- Transverse empty cocircularities counted by time and center.
The constant is uniform in the trajectories. -/
theorem kinetic_delaunay_uniform :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ a b : Fin n → EuclideanSpace ℝ (Fin 2),
    let E := {x : ℝ × EuclideanSpace ℝ (Fin 2) |
      FlipAt (fun i s => a i + s • b i) x.1 x.2}
    E.Finite ∧ E.ncard ≤ n^2 * 2^2^2^(C*(Towers.logStar n+1)) := by
  obtain ⟨f,s,t⟩ := kinetic_delaunay_rate
  obtain ⟨C,p⟩ := s.relax.triple
  refine ⟨C,?_⟩
  intro n hn a b E
  obtain ⟨e,z⟩ := t n hn a b
  exact ⟨e,z.trans (Nat.mul_le_mul_left _ (p n))⟩

end Voronoi
