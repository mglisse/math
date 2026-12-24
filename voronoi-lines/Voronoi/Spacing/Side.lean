import Voronoi.Spacing.List

/-!
# Monotone sublists in order of increasing distance
-/

namespace Voronoi.Spacing

open Finset Exponent Exponent.Count Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {ι : Type} [LinearOrder ι] {T U W : Finset ι}
variable {V : ι → Finset ℝ} {a b k n m h : ℕ} {K R L H w x y z : ℝ} {i j : ι}

variable {v : Fin h → Finset ℝ} {a₀ : Fin h} {t : Fin k → Fin h} {d : Annuli k K}

def sub (d : Annuli k K) (f : Fin m ↪o Fin k) : Annuli m K :=
  ⟨d.core,d.lo ∘ f,d.hi ∘ f,d.core_pos,fun _ => d.lo_pos _,fun _ => d.valid _,
    fun _ => d.near _,fun _ _ h => d.gaps (f.strictMono h)⟩

namespace Windows
variable (q : Windows v a₀ t d y)
include q

theorem restrict (f : Fin m ↪o Fin k) : Windows v a₀ (t ∘ f) (sub d f) y :=
  ⟨q.core,fun _ => q.range _⟩

theorem later (h₁ : Ordered univ v) (p : 1 < K) (b : ∀ i, a₀ < t i) :
    StrictMono t := by
  intro i j l
  obtain ⟨x,hx⟩ := h₁.full _ (mem_univ (t i))
  obtain ⟨z,hz⟩ := h₁.full _ (mem_univ (t j))
  obtain ⟨w,hw⟩ := h₁.full _ (mem_univ a₀)
  have f := h₁.step (mem_univ _) (mem_univ _) (b j) _ hw _ hz
  have g := q.away p l hx hz
  have c := q.core _ hw
  have r := q.distant p j hz
  rw [Real.dist_eq,Real.dist_eq] at g
  rw [Real.dist_eq] at c r
  by_contra! h
  have d : z ≤ x := by
    rcases h.eq_or_lt with a|a
    · have h' := q.away p l (a ▸ hz) hz
      exact (lt_irrefl _ h').elim
    exact (h₁.step (mem_univ _) (mem_univ _) a _ hz _ hx).le
  rcases le_total y z with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at g
    linarith only [g,d,le_abs_self (x-y)]
  rw [abs_of_nonpos (sub_nonpos.mpr h)] at r
  linarith only [r,c,f,neg_le_abs (w-y)]

theorem order (h₁ : Ordered univ v) (p : 1 < K) (l : 2*m < k) :
    ∃ (s : Fin m → Fin h) (e : Annuli m K), Windows v a₀ s e y ∧
      (StrictMono s ∨ StrictAnti s) := by
  obtain ⟨b,f,h⟩ := repeated (m:=m) (fun i => decide (a₀ < t i))
    (by simpa only [Fintype.card_bool] using l)
  let g : Fin m ↪o Fin k := OrderEmbedding.ofStrictMono
    (fun i => f i.castSucc) (fun _ _ a => f.strictMono (Fin.castSucc_lt_castSucc_iff.mpr a))
  have u := q.restrict g
  refine ⟨_,_,u,?_⟩
  have r (i : Fin m) : decide (a₀ < (t ∘ g) i) = b := h i.castSucc
  cases b
  · exact .inr (u.earlier h₁ p (fun i => lt_of_le_of_ne (le_of_not_gt
      (of_decide_eq_false (r i))) (u.diff h₁ p i)))
  exact .inl (u.later h₁ p (fun i => of_decide_eq_true (r i)))

end Windows

end
end Voronoi.Spacing
