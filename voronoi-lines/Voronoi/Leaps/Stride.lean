import Voronoi.Leaps.Walk

/-!
# Uniform pressure separation across different edges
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

/-- Start of a block of m+1 rows. -/
def startRow (z : n*(m+1) ≤ n₀) (i : Fin n) : Fin n₀ :=
  ⟨i.val*(m+1),lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right i.isLt (by omega)) z⟩

theorem stride (p : Measurements S a t) (w₀ : Wide S a b m F W₀) (h : 1 ≤ m)
    (pin : Pinned S O F (fun i _ _ => S.d i) W₀ R e)
    (sp : Powers.Spaced S (fun i => R*upper S b i) (fun i _ _ => S.d i) F W₀)
    (large : 10^30 ≤ R) (z : n*(m+1) ≤ n₀) :
    Pinned S O F (fun i _ _ => S.d i) (Chords.pass W₀ (startRow z)) R e ∧
    Powers.Spaced S (Tilted.start t) (Tilted.scale S) F (Chords.pass W₀ (startRow z)) := by
  have far {i j : Fin n} (lt : i < j) : (startRow z i).val + m < (startRow z j).val := by
    have q := Nat.mul_le_mul_right (m+1) (show i.val+1 ≤ j.val from lt)
    rw [Nat.succ_mul] at q
    change i.val*(m+1) + m < j.val*(m+1)
    omega
  refine ⟨⟨fun _ _ l i => pin.hit l (startRow z i),fun _ _ l i => pin.small l (startRow z i),
    fun _ _ l i => pin.near l (startRow z i),?_⟩,?_⟩
  · intro x y u v l f i j lt
    have q : startRow z i < startRow z j :=
      Fin.lt_def.mpr (lt_of_le_of_lt (Nat.le_add_right _ m) (far lt))
    exact pin.grow l f q
  intro i j lt x y u v r s
  let k : Fin n₀ := ⟨(startRow z i).val+m,(far lt).trans (startRow z j).isLt⟩
  have kj : k < startRow z j := far lt
  have g : ¬ Powers.ShortAt S (W₀ (startRow z j) u v) u v := not_lt.mpr (w₀ s _).span
  have q := full p w₀ h pin sp large (r:=startRow z i) (s:=k) r rfl
  change _ ≤ Tilted.scale S (W₀ (startRow z j) u v) u v
  rw [Tilted.scale,if_neg g]
  exact q.trans ((le_mul_of_one_le_left (S.positive_d _ (w₀ r k).hit.mem).le
    (by linarith only [large] : 1 ≤ R)).trans (pin.grow r s kj))

end
end Voronoi.Leaps
