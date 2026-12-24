import Voronoi.Leaps.Skip

/-!
# Testing all repeated short edges in the selected annuli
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
open Copies
variable {M₀ : ℕ}

variable (p : Powers.Ready S (Tilted.start t) (Tilted.scale S) c ε η J a t B₀)
    (g₀ : Stations.Caps S f) (used : Listed a w f o F W₀)
    (pin : Pinned S O F (length S) W₀ R e) (sp : Powers.Spaced S (fun i => R*w i) (length S) F W₀)
    (large : 201 ≤ R)
section
include p g₀ used pin sp large

theorem enough (h : 3*m ≤ n₀) :
    Pinned S O F (fun i _ _ => S.d i) (Chords.pass W₀ (skip h)) R e ∧
    Powers.Spaced S (Tilted.start t) (Tilted.scale S) F (Chords.pass W₀ (skip h)) := by
  have small {x y : S.label} (l : F x y) (i) :
      length S (W₀ i x y) x y ≤ S.d (W₀ i x y) :=
    Aspect.span (pin.hit l i).mem (pin.hit l i).left (pin.hit l i).right
  have big (i) (hi : i ∈ S.M) : S.d i ≤ Tilted.start t i := by
    unfold Tilted.start
    linarith only [diameter_le p.measured hi,p.measured.pt _ hi]
  refine ⟨⟨fun _ _ l i => pin.hit l (skip h i),
    fun _ _ l i => le_trans (pin.small l (skip h i)) (small l _),
    fun _ _ l i z w => (pin.near l (skip h i) z w).trans
      (mul_le_mul_of_nonneg_left (small l _) zero_le_two),?_⟩,?_⟩
  · intro x y u v l g i j lt
    exact (mul_le_mul_of_nonneg_left (big _ (pin.hit l (skip h i)).mem)
      (by linarith only [large] : 0 ≤ R)).trans
      ((growth p g₀ used pin sp large h lt l g).trans (small g _))
  intro i j lt x y u v l g
  have b := big _ (pin.hit l (skip h i)).mem
  have c := (S.positive_d _ (pin.hit l (skip h i)).mem).le.trans b
  have s₀ := (le_mul_of_one_le_left c (show 1 ≤ R by linarith only [large])).trans
    (growth p g₀ used pin sp large h lt l g)
  unfold Tilted.scale
  split
  · exact s₀
  exact s₀.trans (small g _)

end

def size (V : Motion χ) (M₀ : ℕ) := words V (3*Powers.rows V M₀)
def cost (V : Motion χ) (M₀ : ℕ) (π : ℕ → ℕ) := TwoScales.cost V (3*Powers.rows V M₀) (Powers.cost V M₀ π)

theorem slow (V : Motion χ) (M₀ : ℕ) (p : Slow π) : Slow (cost V M₀ π) :=
  TwoScales.slow_cost V _ (Powers.slow V M₀ p)

variable (test : Stations.AngleTest (χ:=χ) c M₀ π)
    (step : 20100 < ε/100000*R)
include g₀ p test large step

theorem graph (V : Motion χ) {W₀ : Chords.Table S (size V M₀)}
    {δ : Annuli (size V M₀) (ratio 32 R)}
    (ring₀ : Powers.Rings S w (length S) O F W₀ R δ) (used : Listed a w f o F W₀) :
    Price id (fun x _ => x) F (cost V M₀ π (levels S.n)) := by
  refine Price.steps (m:=V.need+3*Powers.rows V M₀) (tag S O (length S) W₀)
    (Nat.lt_succ_self _) (fun x y _ r => cover S O (length S) W₀ r x y) ?_
  intro key ord
  let W := fun x y => F x y ∧ ∀ t, tag S O (length S) W₀ key (ord t) x y
  have b : ∀ ⦃x y⦄, W x y → F x y := fun _ _ h => h.1
  cases key with
  | none =>
    exact (ring₀.table.move V (by omega) ord b (fun _ _ h => h.2)).grow (Nat.le_add_right _ _)
  | some e =>
    have pin := ring₀.table.pin (e:=e) ord b (fun _ _ h => h.2)
    have gap := ring₀.gaps (e:=e) ord b (fun _ _ h => h.2)
    have sub : Listed a w f o W (Chords.pass W₀ ord) := fun _ _ h r => used (b h) (ord r)
    obtain ⟨a₀,b₀⟩ := enough p g₀ sub pin gap large (m:=Powers.rows V M₀) (by omega)
    exact (Powers.blocks V p test large step le_rfl a₀ b₀).grow (Nat.le_add_left _ _)

end
end Voronoi.Leaps
