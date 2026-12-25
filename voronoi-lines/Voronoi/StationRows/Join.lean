import Voronoi.StationRows.Data

/-!
# At the common first line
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

namespace Window

variable (q₀ : Window T V E L P₀ Y c ε η R H τ)
include q₀

theorem neighbor (m : e ∈ E) (u : z ∈ E) (h : V a e = V a z) (i j k : Fin n) :
    1000000*dist (contact T i e false) (contact T j z false) ≤ P₀.diam (T.X k e) := by
  have p := q₀.pin (one (a:=false) m m rfl) i k
  have q := q₀.pin (one u m h.symm) j k
  apply le_of_mul_le_mul_left _ q₀.positive
  have r := mul_le_mul_of_nonneg_left (dist_triangle_right (contact T i e false)
    (contact T j z false) (Y e)) q₀.positive.le
  linarith only [p,q,r,mul_le_mul_of_nonneg_right q₀.size (q₀.diam m k).le,q₀.diam m k]

theorem left (m : e ∈ E) (u : z ∈ E) (h : V false e = V false z) (lt : i < j) :
    Check S R P₀ (T.X i e) (T.X j z) (T.l e).1 τ := by
  have x := q₀.outer _ m i
  have y := q₀.outer _ u j
  have r := q₀.sign _ u j
  have a : (T.l z).1 = (T.l e).1 := q₀.copies.fixed false u m h.symm
  have p := q₀.neighbor m u h i j i
  have q := q₀.neighbor u m h.symm j i j
  change 1000000*dist (S.Q _ (T.l e).1) (S.Q _ (T.l z).1) ≤ _ at p
  change 1000000*dist (S.Q _ (T.l z).1) (S.Q _ (T.l e).1) ≤ _ at q
  rw [dist_comm,dist_eq_norm,a] at p q
  rw [a] at r
  exact ⟨x.mem,y.mem,x.left,a ▸ y.left,q₀.sign _ m i,r,
    by linarith only [p,q₀.diam m i],by linarith only [q,q₀.diam u j],
    q₀.order _ _ m _ u h _ _ lt⟩

end Window

end
end Voronoi.StationRows
