import Voronoi.Spacing.Choose

/-!
# Keeping the scalar windows on one side of the central interval
-/

namespace Voronoi.Spacing

open Finset Exponent Exponent.Count Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {ι : Type} [LinearOrder ι] {T U W : Finset ι}
variable {V : ι → Finset ℝ} {a b k n m h : ℕ} {K R L H w x y z : ℝ} {i j : ι}

variable {v : Fin h → Finset ℝ} {a₀ : Fin h} {t : Fin k → Fin h} {d : Annuli k K}

structure Windows (v : Fin h → Finset ℝ) (a₀ : Fin h) (t : Fin k → Fin h)
    (d : Annuli k K) (y : ℝ) : Prop where
  core : ∀ x ∈ v a₀, dist x y ≤ d.core
  range : ∀ i, ∀ x ∈ v (t i), dist x y ∈ Set.Icc (d.lo i) (d.hi i)

namespace Windows
variable (q : Windows v a₀ t d y)
include q

theorem distant (p : 1 < K) (i : Fin k) (mx : x ∈ v (t i)) : d.core < dist x y :=
  (lt_mul_of_one_lt_left d.core_pos p).trans_le ((d.near i).trans (q.range _ _ mx).1)

theorem diff (h₁ : Ordered univ v) (p : 1 < K) (i : Fin k) : t i ≠ a₀ := by
  obtain ⟨x,hx⟩ := h₁.full (t i) (mem_univ _)
  exact fun e => (q.distant p i hx).not_ge (q.core _ (e ▸ hx))

theorem away (p : 1 < K) {i j : Fin k} (l : i < j)
    (mx : x ∈ v (t i)) (mz : z ∈ v (t j)) : dist x y < dist z y :=
  (q.range _ _ mx).2.trans_lt ((lt_mul_of_one_lt_left ((d.lo_pos _).trans_le
    (d.valid _)) p).trans_le ((d.gaps l).trans (q.range _ _ mz).1))

theorem earlier (h₁ : Ordered univ v) (p : 1 < K) (b : ∀ i, t i < a₀) :
    StrictAnti t := by
  intro i j l
  obtain ⟨x,hx⟩ := h₁.full _ (mem_univ (t i))
  obtain ⟨z,hz⟩ := h₁.full _ (mem_univ (t j))
  obtain ⟨w,hw⟩ := h₁.full _ (mem_univ a₀)
  have f := h₁.step (mem_univ _) (mem_univ _) (b j) _ hz _ hw
  have g := q.away p l hx hz
  have c := q.core _ hw
  have r := q.distant p j hz
  rw [Real.dist_eq,Real.dist_eq] at g
  rw [Real.dist_eq] at c r
  by_contra! h
  have d : x ≤ z := by
    rcases h.eq_or_lt with a|a
    · have h' := q.away p l hx (a ▸ hx)
      exact (lt_irrefl _ h').elim
    exact (h₁.step (mem_univ _) (mem_univ _) a _ hx _ hz).le
  rcases le_total z y with h|h
  · rw [abs_of_nonpos (by linarith : z-y ≤ 0)] at g
    linarith only [g,d,neg_le_abs (x-y)]
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at r
  linarith only [r,c,f,le_abs_self (w-y)]

end Windows

end
end Voronoi.Spacing
