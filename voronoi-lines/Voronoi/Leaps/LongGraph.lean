import Voronoi.Leaps.Stride

/-!
# Long edges with paths extending by an arbitrary fixed positive power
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
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {f : Frame R3} {s₁ : Bool} {w : Finset S.label → ℝ}
variable {b : Finset S.label → ℝ}
open TwoScales Precision
variable {W₀ : Chords.Table S n₀} {B₀ : Stations.Data S.label} {π : ℕ → ℕ}
variable {M₀ : ℕ}

open Copies

def longSize (V : Motion χ) (M₀ m : ℕ) := words V (Powers.rows V M₀*(m+1))
def longCost (V : Motion χ) (M₀ m : ℕ) (π : ℕ → ℕ) :=
  TwoScales.cost V (Powers.rows V M₀*(m+1)) (Powers.cost V M₀ π)

theorem slow_long (V : Motion χ) (M₀ m : ℕ) (p : Slow π) : Slow (longCost V M₀ m π) :=
  TwoScales.slow_cost V _ (Powers.slow V M₀ p)

theorem longGraph (p : Powers.Ready S (Tilted.start t) (Tilted.scale S) c ε η J a t B₀)
    (test : Stations.AngleTest (χ:=χ) c M₀ π) (h : 1 ≤ m)
    (large : 10^30 ≤ R) (step : 20100 < ε/100000*R)
    (V : Motion χ) {W₀ : Chords.Table S (longSize V M₀ m)}
    {δ : Annuli (longSize V M₀ m) (ratio 32 R)}
    (ring₀ : Powers.Rings S (upper S b) (fun i _ _ => S.d i) O F W₀ R δ)
    (used : Wide S a b m F W₀) :
    Price id (fun x _ => x) F (longCost V M₀ m π (levels S.n)) := by
  let L := fun (i : Finset S.label) (_ _ : S.label) => S.d i
  refine Price.steps (m:=V.need+Powers.rows V M₀*(m+1)) (tag S O L W₀)
    (Nat.lt_succ_self _) (fun x y _ r => cover S O L W₀ r x y) ?_
  intro key ord
  let W := fun x y => F x y ∧ ∀ t, tag S O L W₀ key (ord t) x y
  have sub : ∀ ⦃x y⦄, W x y → F x y := fun _ _ h => h.1
  cases key with
  | none =>
    exact (ring₀.table.move V (by omega) ord sub (fun _ _ h => h.2)).grow (Nat.le_add_right _ _)
  | some e =>
    have pin := ring₀.table.pin (e:=e) ord sub (fun _ _ h => h.2)
    have gap := ring₀.gaps (e:=e) ord sub (fun _ _ h => h.2)
    have use₀ : Wide S a b m W (Chords.pass W₀ ord) := fun _ _ h r => used (sub h) (ord r)
    obtain ⟨a₀,b₀⟩ := stride p.measured use₀ h pin gap large (n:=Powers.rows V M₀) (by omega)
    exact (Powers.blocks V p test (by linarith only [large]) step le_rfl a₀ b₀).grow
      (Nat.le_add_left _ _)

end
end Voronoi.Leaps
