import Voronoi.CylinderTest.Sparse
import Voronoi.Exponent.Polar
import Voronoi.Exponent.Codes

/-!
# Two ways to use separated angular intervals
-/

namespace Voronoi.CylinderTest

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {d n m b q : ℕ} {p : Departure.Gauge}
variable {N O : R3} {H A B ε δ : ℝ} {l₁ z₁ : Fin n → ℝ}

variable {S : Sample R3 χ} {F : S.label → S.label → Prop}
variable {p₀ : Polar.Test R3 q χ} {N₀ : ℕ}

/-- The first comparison uses the location of the center.
The second uses the contact normal and the product inequality. -/
def Signal (S : Sample R3 χ) (p : Departure.Gauge) (δ H : ℝ)
    (N : R3) (L U : ℝ) (x y : S.label) : Fin 2 → Prop
  | 0 => ∃ k, Polar.Witness S N δ k x y ∧ Polar.β S N k ∈ Set.Icc L U
  | _ => Window S 0 N H (p.ε/64) L (min U (p.ε/4)) x y

/-- Only the upper ends of the intervals may need clipping. A witness
on each step certifies that these intervals remain nonempty. -/
theorem clipped (P : Departure.Net p) (len : windows P (loss χ) = m)
    (unit : ‖N‖ = 1) (pos : ∀ k, 0 < l₁ k)
    (gap : ∀ ⦃k j⦄, k < j → 32*p.K*z₁ k ≤ l₁ j)
    (e : Fin m ↪o Fin n)
    (all : ∀ ⦃x y⦄, F x y → ∀ k, Window S 0 N H (p.ε/64) (l₁ (e k))
      (min (z₁ (e k)) (p.ε/4)) x y) :
    Sparse univ F q (16*(4*cost P (loss χ))) := by
  by_cases ne : ∃ x y, F x y
  case neg => exact Sparse.empty fun x y g => ne ⟨x,y,g⟩
  obtain ⟨x,y,t⟩ := ne
  refine sparse P len unit (fun k => pos (e k)) ?_ ?_ ?_ all
  · intro k
    obtain ⟨i,u,⟨a,b⟩,_⟩ := all t k
    exact a.trans b
  · intro k
    linarith only [min_le_right (z₁ (e k)) (p.ε/4)]
  intro k j lt
  exact (mul_le_mul_of_nonneg_left (min_le_left ..)
    (by have := p.large; linarith)).trans (gap (e.strictMono lt))

abbrev lists (m b : ℕ) := 2*(m+b)+1
def charge (P : Departure.Net p) (D m b l : ℕ) := 2^(lists m b)*(l+16*(4*cost P D))

theorem signals (P : Departure.Net p) (len : windows P (loss χ) = m)
    (unit : ‖N‖ = 1) (test : p₀.Controls S N₀) (hn : n = lists m p₀.b)
    (pos : ∀ k, 0 < l₁ k) (valid : ∀ k, l₁ k ≤ z₁ k)
    (gap : ∀ ⦃k j⦄, k < j → p₀.K*z₁ k ≤ l₁ j)
    (far : ∀ ⦃k j⦄, k < j → 32*p.K*z₁ k ≤ l₁ j)
    (cover : ∀ x y, F x y → ∀ k, ∃ b, Signal S p p₀.δ H N (l₁ k) (z₁ k) x y b) :
    Sparse univ F q (charge P (loss χ) m p₀.b N₀) := by
  have many : Fintype.card (Fin 2)*(m+p₀.b) < n := by simp [hn,lists]
  unfold charge
  rw [← hn,show 2^n = (Fintype.card (Fin 2))^n by simp]
  refine Sparse.steps (fun b k x y => Signal S p p₀.δ H N (l₁ k) (z₁ k) x y b)
    many cover ?_
  intro b r
  let e {l} (f : l ≤ m+p₀.b+1) : Fin l ↪o Fin n :=
    (Fin.castLEOrderEmb f).trans r
  fin_cases b
  · let z := e (l:=p₀.b) (by omega)
    refine ((test N unit (l₁ ∘ z) (z₁ ∘ z) (fun _ => pos _) (fun _ => valid _)
      (fun _ _ lt => gap (z.strictMono lt))).grow (Nat.le_add_right ..)).mono ?_
    exact fun _ _ g k => g.2 (Fin.castLE (by omega) k)
  · refine (clipped (z₁:=z₁) (H:=H) (S:=S) P len unit pos far (e (by omega))
      ?_).grow (Nat.le_add_left ..)
    exact fun _ _ g t => g.2 (Fin.castLE (by omega) t)

end
end Voronoi.CylinderTest
