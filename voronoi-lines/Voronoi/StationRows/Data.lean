import Voronoi.StationBands.Price
import Voronoi.CourseSeries.Price

/-!
# Pinned contacts with a choice of two angular signs
-/

namespace Voronoi.StationRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps Stations StationStars
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {P₀ : Stations.Data S.label} {τ ρ : Bool}
variable {t₀ : Fin b → Fin n} {J₀ : ℕ}

/-- The order on incident edges is given either by the assigned
lengths or by the radii. The short paths will later allow a choice
of observations from several rows. -/
structure Window (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z) (L : ℕ)
    (P₀ : Stations.Data S.label) (Y : Z → R3) (c ε η R H : ℝ) (τ : Bool) : Prop
    extends Seen T V E L where
  board : Board S c ε η R P₀
  size : 10000000 ≤ H
  sign : ∀ e ∈ E, ∀ i, P₀.code (T.X i e) (T.l e).1 = τ
  pin : ∀ ⦃e z⦄, Walk V E e 4 z → ∀ i j,
    H*dist (contact T i e false) (Y z) ≤ P₀.diam (T.X j z)
  base : ∀ ⦃e z⦄, Walk V E e 4 z → ∀ j o,
    H*dist (T.Q e o) (Y z) ≤ P₀.diam (T.X j z)
  order : ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z → ∀ i j, i < j →
    Earlier S R P₀ (T.X i e) (T.X j z)

theorem one (m : e ∈ E) (u : z ∈ E) (h : V a e = V a z) :
    Walk V E e 4 z := ((Walk.start m).next h u).long (by decide)

namespace Window

variable (q₀ : Window T V E L P₀ Y c ε η R H τ)
include q₀

theorem positive : 0 < H := by linarith only [q₀.size]

theorem diam (m : e ∈ E) (i) : 0 < P₀.diam (T.X i e) :=
  q₀.board.pd (q₀.outer _ m i).mem

theorem sub (u : F ⊆ E) (t : Fin b ↪o Fin n) :
    Window (T.pick t) V F L P₀ Y c ε η R H τ :=
  ⟨(q₀.toSeen.sub u).pick t,q₀.board,q₀.size,fun _ m i => q₀.sign _ (u m) (t i),
    fun _ _ h i j => q₀.pin (h.sub u) (t i) (t j),
    fun _ _ h j => q₀.base (h.sub u) (t j),
    fun _ _ m _ v eq _ _ l => q₀.order _ _ (u m) _ (u v) eq _ _ (t.strictMono l)⟩

end Window

end
end Voronoi.StationRows
