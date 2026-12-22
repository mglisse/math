import Voronoi.Local.Skip
import Voronoi.Stations.Intervals

/-!
# A grid cell for each set of contacts
-/

namespace Voronoi.Local

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {A₀ : Finset R3} {C₀ : Finset S.label → Finset R3} {r₀ : Finset S.label → ℕ}
variable {F₀ : Finset (Finset S.label)} {o : Finset S.label → Finset S.label}
open Stations

def row (S : Sample R3) (i : Finset S.label) : ℝ := 2^Dyadic.idx (S.d i)

theorem pos (S : Sample R3) (i : Finset S.label) : 0 < row S i := by
  unfold row
  positivity

theorem limits (mi : i ∈ S.M) : row S i ≤ S.d i ∧ S.d i ≤ 2*row S i :=
  Dyadic.band (S.positive_d _ mi) rfl

theorem left_lt (P : Angles) :
    Falling.left P S i < Falling.left P S j ↔ row S i < row S j :=
  mul_lt_mul_iff_right₀ (mul_pos (by norm_num) (Falling.threshold_pos P))

theorem left_le (P : Angles) :
    Falling.left P S i ≤ Falling.left P S j ↔ row S i ≤ row S j :=
  le_iff_le_iff_lt_iff_lt.mpr (left_lt P)

theorem left_bound (P : Angles) (m : Falling.left P S i ≤ T) : 2*row S i ≤ T := by
  have v : 1 ≤ Falling.threshold P := by
    unfold Falling.threshold
    linarith only [Width.pos_cut (P.atQ 0)]
  apply le_trans _ m
  exact mul_le_mul_of_nonneg_right (by linarith only [v]) (pos S i).le

theorem idx_lt (h : row S i < row S j) : Dyadic.idx (S.d i) < Dyadic.idx (S.d j) := by
  by_contra! deny
  exact h.not_ge (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) deny)

def stepsize (S : Sample R3) (t : Finset S.label → ℝ) (J δ : ℝ) (i j : Finset S.label) :=
  10000000000000000*J*t i ≤ δ*S.d j

structure Cells (S : Sample R3) (C₀ : Finset S.label → Finset R3) : Prop where
  mem : ∀ i ∈ S.M, ∀ x ∈ i, S.Q i x ∈ C₀ i
  nested : ∀ i ∈ S.M, ∀ j ∈ S.M, ∀ {X}, X ∈ C₀ i → X ∈ C₀ j → row S i ≤ row S j →
    C₀ i ⊆ C₀ j
  near : ∀ i ∈ S.M, ∀ X ∈ C₀ i, ∀ Y ∈ C₀ i, dist X Y ≤ 1024*S.d i
  grid : ∃ Z : Finset R3, ∃ f : Anchors.Grid Z, ∀ i ∈ S.M, ∃ l : ℕ, ∃ z,
    16*row S i ≤ f.scale l ∧ C₀ i = Z.filter fun x => f.point l x = z

structure Region (P : Angles) (S : Sample R3) (c ε η J δ : ℝ) (a t : Finset S.label → ℝ)
    (C₀ : Finset S.label → Finset R3) (r₀ : Finset S.label → ℕ) : Prop
    extends Falling.Ordinary S c ε η J δ a t (fun _ => 0) where
  faces : ∃ U, Travel.Cap S U
  rows : ∀ i ∈ S.M, ∀ j ∈ S.M, row S i < row S j → 4*row S i ≤ row S j
  cells : Cells S C₀
  layers : Layers S.M (Falling.left P S) t C₀ r₀ (stepsize S t J δ)

end
end Voronoi.Local
