import Voronoi.StationRows.Face

/-!
# Both contacts remain close on incident edges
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

structure Together (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z)
    (P₀ : Stations.Data S.label) (ρ : Bool) : Prop where
  sign : ∀ e ∈ E, ∀ i, P₀.code (T.X i e) (T.l e).2 = ρ
  low : ∀ e ∈ E, ∀ z ∈ E, V true e = V true z → ∀ i j,
    100000*StationBands.len T i e ≤ P₀.diam (T.X j z)

namespace Window

variable (q₀ : Window T V E L P₀ Y c ε η R H τ)
include q₀
variable (u₀ : Together T V E P₀ ρ)
include u₀

theorem partner (m : e ∈ E) (u : z ∈ E) (h : V true e = V true z) (i j k : Fin n) :
    10*dist (contact T i e true) (contact T j z true) ≤ P₀.diam (T.X k e) := by
  have p := u₀.low _ m _ m rfl i k
  have q := u₀.low _ u _ m h.symm j k
  unfold StationBands.len at p q
  let x := contact T i e true
  let y := contact T j z true
  let r := contact T i e false
  let t := contact T j z false
  have a : 100000*dist x r ≤ P₀.diam (T.X k e) := p
  have b : 100000*dist y t ≤ P₀.diam (T.X k e) := q
  have g : 1000000*dist r t ≤ P₀.diam (T.X k e) := q₀.neighbor m u h i j k
  change 10*dist x y ≤ _
  linarith only [a,b,g,dist_triangle x r y,dist_triangle_right r y t,q₀.diam m k]

theorem check (m : e ∈ E) (u : z ∈ E) (h : V true e = V true z) (lt : i < j) :
    Check S R P₀ (T.X i e) (T.X j z) (T.l e).2 ρ := by
  have x := q₀.outer _ m i
  have y := q₀.outer _ u j
  have r := u₀.sign _ u j
  have a : (T.l z).2 = (T.l e).2 := q₀.copies.fixed true u m h.symm
  have p := q₀.partner u₀ m u h i j i
  have q := q₀.partner u₀ u m h.symm j i j
  change 10*dist (S.Q _ (T.l e).2) (S.Q _ (T.l z).2) ≤ _ at p
  change 10*dist (S.Q _ (T.l z).2) (S.Q _ (T.l e).2) ≤ _ at q
  rw [dist_comm,dist_eq_norm,a] at p q
  rw [a] at r
  exact ⟨x.mem,y.mem,x.right,a ▸ y.right,u₀.sign _ m i,r,p,q,q₀.order _ _ m _ u h _ _ lt⟩

end Window

end
end Voronoi.StationRows
