import Voronoi.Leaps.Pressure
import Voronoi.Annular.Graph

/-!
# Skipping two rows to reach the original pressure test
-/

namespace Voronoi.Leaps

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ContactOrder hiding value
open ShortPairs Midpoints
variable {b : Frame R3} {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {f : Frame R3} {s₁ : Bool} {w : Finset S.label → ℝ}
open TwoScales Precision
variable {W₀ : Chords.Table S n₀} {B₀ : Stations.Data S.label} {π : ℕ → ℕ}
variable {o : S.label → S.label → Bool}

/-- Information required at an appearance, independent of the annuli. -/
structure Entry (S : Sample R3 χ) (a w : Finset S.label → ℝ) (f : Frame R3)
    (o : S.label → S.label → Bool) (i : Finset S.label) (x y : S.label) : Prop where
  hit : S.Hit i x y
  thin : length S i x y ≤ a i*S.d i
  low : a i*S.d i ≤ w i
  high : w i ≤ S.d i
  size : S.d i * length S i x y ≤ (w i)^2
  sign : Sign S a f i x (o x y)
  tiny : Tiny S a i x y

theorem Entry.row (p : Entry S a w f o i x y)
    (g : ∀ z, z = x ∨ z = y → dist (S.Q i z) O ≤ 2*length S i x y) :
    Row S a w O i x y := ⟨p.hit,p.thin,p.low,p.high,p.size,g⟩

def Listed (a w : Finset S.label → ℝ) (f : Frame R3)
    (o : S.label → S.label → Bool) (F : S.label → S.label → Prop) (W₀ : Chords.Table S n₀) :=
  ∀ ⦃x y⦄, F x y → ∀ t, Entry S a w f o (W₀ t x y) x y

def skip (h : 3*m ≤ n₀) (i : Fin m) : Fin n₀ := ⟨3*i.val,by omega⟩
def next (h : 3*m ≤ n₀) (i : Fin m) : Fin n₀ := ⟨3*i.val+1,by omega⟩
def third (h : 3*m ≤ n₀) (i : Fin m) : Fin n₀ := ⟨3*i.val+2,by omega⟩

variable (p : Powers.Ready S (Tilted.start t) (Tilted.scale S) c ε η J a t B₀)
    (g : Stations.Caps S f) (used : Listed a w f o F W₀)
    (pin : Pinned S O F (length S) W₀ R e) (sp : Powers.Spaced S (fun i => R*w i) (length S) F W₀)
    (large : 201 ≤ R)
include p g used pin sp large

theorem growth (h : 3*m ≤ n₀) {i j : Fin m} (lt : i < j)
    (l : F x y) (b₁ : F u v) :
    R * Tilted.start t (W₀ (skip h i) x y) ≤ length S (W₀ (skip h j) u v) u v := by
  have b : skip h i < next h i := Nat.lt_succ_self _
  have z : next h i < third h i := Nat.lt_succ_self _
  have c₀ : third h i < skip h j := by
    change 3*i.val+2 < 3*j.val
    omega
  have w₀ {i j : Fin n₀} (lt : i < j) : w (W₀ i x y) ≤ length S (W₀ j x y) x y := by
    have d := used l i
    exact (le_mul_of_one_le_left ((length_pos d.hit).le.trans (d.thin.trans d.low))
      (show 1 ≤ R by linarith only [large])).trans (sp lt l l)
  have a₀ := used l (skip h i)
  have b₀ := used l (next h i)
  have d₀ := used l (third h i)
  have z₀ := (mul_le_mul_of_nonneg_right large (length_pos b₀.hit).le).trans (pin.grow l l z)
  have jump := pressure p.measured (a₀.row (pin.near l _)) (b₀.row (pin.near l _))
    (d₀.row (pin.near l _)) g b₀.sign d₀.sign a₀.tiny (w₀ b)
    ((w₀ z).trans (d₀.thin.trans d₀.low)) z₀ (pin.small l _)
  exact (mul_le_mul_of_nonneg_left jump.le (by linarith only [large] : 0 ≤ R)).trans (sp c₀ l b₁)

end
end Voronoi.Leaps
