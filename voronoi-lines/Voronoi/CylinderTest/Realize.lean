import Voronoi.CylinderTest.Window

/-!
# The cylinder comparison for recorded triples
-/

namespace Voronoi.CylinderTest

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {d n m b q : ℕ} {p : Departure.Gauge}
variable {N O : R3} {H A B ε δ : ℝ} {l₁ z₁ : Fin n → ℝ}

open Filter Exposure
open scoped Topology

variable {S : Sample R3 (some d)} {x y : S.label}
variable {V : Finset S.label} {E : Finset (S.label × S.label)}

/-- Once the tested set is fixed, each of its pairs can lose
only boundedly many steps. The empty test always succeeds. -/
theorem record (P : Departure.Net p) (axes : Fin P.m → Frame R3)
    (good : ∀ T : R3, ‖T‖ = 1 → inner ℝ N T = 0 →
      (axes (P.code T)).N = N ∧ ‖T-(axes (P.code T)).T‖ < p.ε)
    (unit : ‖N‖ = 1) (pos : ∀ k, 0 < l₁ k) (cap : ∀ k, 4*z₁ k ≤ p.ε)
    (gap : ∀ ⦃k j⦄, k < j → 32*p.K*z₁ k ≤ l₁ j)
    (roles : ∀ z ∈ V, S.color z = S.color x ∨ S.color z = S.color y)
    (obs : ∀ k, Window S O N H (p.ε/64) (l₁ k) (z₁ k) x y) :
    ∃ w : Fin n → Fin P.m, ∀ᶠ Y in 𝓝 (start S),
      Good Y (fun _ _ _ _ _ => True) →
      Coded (loss d 4) V Y.1 O (axes ∘ w) (2*(2*H)) x y p.ε
        (fun k => l₁ k/2/4) (fun k => 2*(2*z₁ k)) := by
  choose W w h using fun k => (obs k).letter P axes good unit (pos k) (cap k)
  have inj := separate pos gap (fun k => (h k).2.1)
  refine ⟨w,?_⟩
  filter_upwards [eventually_all.mpr fun k => (h k).2.2] with Y keep g
  constructor
  · intro k
    exact keep k ∅ (g.pair ⟨(h k).1,0,by simp⟩)
  intro U sub size a b
  have clear := Exposure.clear (S:=S) (band:=fun k J => W k = J)
    (fun _ _ _ c e => inj (c.trans e.symm)) size
  exact clear.imp fun k u =>
    keep k U (g.pair (u _ rfl x y (h k).1 a b (fun _ m => roles _ (sub m))))

/-- Realize all the observations in a single perturbation, and
then pass to a common word. No global genericity hypothesis is needed. -/
theorem realized (P : Departure.Net p) (len : windows P (loss d 4) = n)
    (unit : ‖N‖ = 1) (pos : ∀ k, 0 < l₁ k) (valid : ∀ k, l₁ k ≤ z₁ k)
    (cap : ∀ k, 4*z₁ k ≤ p.ε) (gap : ∀ ⦃k j⦄, k < j → 32*p.K*z₁ k ≤ l₁ j)
    (ends : E ⊆ V ×ˢ V) (ne : ∀ e ∈ E, e.1 ≠ e.2)
    (roles : ∀ e ∈ E, ∀ z ∈ V, S.color z = S.color e.1 ∨ S.color z = S.color e.2)
    (obs : ∀ e ∈ E, ∀ k, Window S O N H (p.ε/64) (l₁ k) (z₁ k) e.1 e.2) :
    E.card ≤ cost P (loss d 4) * V.card := by
  obtain ⟨axes,good⟩ := P.axes N unit
  choose w h using fun e : ↥E => record P axes good unit pos cap gap
    (roles e e.property) (obs e e.property)
  obtain ⟨Y,keep,g⟩ := Exposure.realize (eventually_all.mpr h)
  have ang : Axial.Directions V Y.1 := by
    intro i j _ _ l
    have self (a : S.label) : (Y.1 a).Same (Y.1 a) := ⟨rfl,.inl rfl⟩
    exact ⟨g.skew.different l (self i) (self j),g.skew.different l (self i) (self j).reverse⟩
  refine count (l₀:=fun k => l₁ k/2/4) (z₀:=fun k => 2*(2*z₁ k)) (S:=2*(2*H)) (O:=O)
    P len ⟨?_,?_,?_,?_⟩ ang ends ne axes (fun e a => ⟨w ⟨e,a⟩,keep ⟨e,a⟩ g⟩)
  · intro k
    linarith only [pos k]
  · intro k
    linarith only [pos k,valid k]
  · intro k
    linarith only [cap k]
  intro k j l
  linarith only [gap l]

end
end Voronoi.CylinderTest
