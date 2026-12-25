import Voronoi.SlowTurns.Rise

/-!
# Comparing normals at two steps of incident edges
-/

namespace Voronoi.SlowTurns

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys Travel TurnKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q B : R3} {σ : Bool → Bool}
variable {p : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}

variable (d₀ : Data S U D H M c p) (s : Sizes M c K) (w : Gaps S.M p T V E L K)
include d₀ s w
variable (l₀ : e ∈ E) (m₀ : z ∈ E) (eq : V a e = V a z) (lt : j < i)
    (low : T.rad p e i ≤ M*Travel.scale S D (T.X i e))
include l₀ m₀ eq lt low

theorem motion (hx : l ∈ T.X i e) (hy : l ∈ T.X j z) :
    dist (normal S (T.X i e) l) (normal S (T.X j z) l) ≤
      (6+3*M)*Travel.scale S D (T.X i e) := by
  let A := normal S (T.X i e) l
  let B := normal S (T.X j z) l
  let X := p (T.X i e)
  let Y := p (T.X j z)
  let C := p (T.C e)
  let Z₀ := p (T.C z)
  have f : dist C Z₀ ≤ dist X C :=
    (le_mul_of_one_le_left dist_nonneg s.one).trans (w.close a _ l₀ _ m₀ eq i)
  have g : dist Y Z₀ ≤ dist X C :=
    (le_mul_of_one_le_left dist_nonneg s.one).trans (w.later a _ m₀ _ l₀ eq.symm j i lt)
  have b := rise d₀.input s w l₀ m₀ eq lt low
  have cmp : Travel.scale S D (T.X j z) ≤ Travel.scale S D (T.X i e) :=
    div_le_div_of_nonneg_left d₀.high.pos.le (S.positive_r _ (w.next l₀ i))
      (by linarith only [b,S.positive_r _ (w.next l₀ i)])
  have ax : dist A X ≤ 3*Travel.scale S D (T.X i e) := d₀.near _ (w.next l₀ i) l hx
  have by₀ : dist B Y ≤ 3*Travel.scale S D (T.X j z) := d₀.near _ (w.next m₀ j) l hy
  change dist A B ≤ _
  change dist X C ≤ _ at low
  linarith only [ax,by₀,cmp,low,f,g,dist_triangle A X B,dist_triangle X C B,
    dist_triangle C Z₀ B,dist_triangle_left Z₀ B Y,dist_comm B Y]

end
end Voronoi.SlowTurns
