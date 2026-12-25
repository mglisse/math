import Voronoi.StationSeries.Walk

/-!
# Pressure gaps along a walk
-/

namespace Voronoi.StationSeries

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps StationRows RadialKeys AnchorRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {P₀ : Stations.Data S.label} {τ ρ : Bool}
variable {t₀ : Fin b → Fin n} {J₀ : ℕ}
variable {w : Finset S.label → ℝ} {a₁ : Bool}

structure Fixed (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z) (L : ℕ)
    (P₀ : Stations.Data S.label) (Y : Z → R3) (c ε η R H : ℝ) (τ : Bool) : Prop
    extends Series T V E L P₀.size Y H where
  plan : Stations.Plan S c ε η R P₀
  big : 10000000 ≤ H
  sign : ∀ e ∈ E, ∀ i, P₀.code (T.X i e) (T.l e).1 = τ
  pin : ∀ e ∈ E, ∀ i, Stays T P₀.size Y H e i false

namespace Fixed
variable (p : Fixed T V E L P₀ Y c ε η R H τ)
include p

theorem highH : 2 ≤ H := by linarith only [p.big]

theorem pair (m : e ∈ E) (u : z ∈ E) (h : V a e = V a z) (lt : i < j) :
    2*P₀.size (T.X i e) ≤ P₀.size (T.X j z) :=
  (mul_le_mul_of_nonneg_right p.highH (p.pos m i).le).trans (p.later _ _ m _ u h _ _ lt)

theorem earlier (m : e ∈ E) (u : z ∈ E) (h : V a e = V a z) (lt : i < j) :
    Stations.Earlier S R P₀ (T.X i e) (T.X j z) := by
  have x := (p.outer _ m i).mem
  have y := (p.outer _ u j).mem
  have t := p.pair m u h lt
  exact Or.inl ⟨p.plan.jump _ x _ y t,p.plan.apart _ x _ y t⟩

theorem jump (u : Walk V E e k z) (gap : i.val+k < j.val) :
    100000*P₀.time (T.X i e) ≤ P₀.diam (T.X j z) := by
  have x := (p.outer _ u.root i).mem
  have y := (p.outer _ u.last j).mem
  have r : H*dist (Y e) (Y e) ≤ P₀.size (T.X i e) := by
    rw [dist_self,mul_zero]
    exact (p.pos u.root _).le
  have s := p.plan.jump _ x _ y (along p.toSeries p.highH u gap r).1
  linarith only [s,p.plan.pt x]

end Fixed

end
end Voronoi.StationSeries
