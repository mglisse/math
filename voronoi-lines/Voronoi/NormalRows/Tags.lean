import Voronoi.NormalRows.Scheme

/-!
# One angular case or a pair of signs
-/

namespace Voronoi.NormalRows

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys Travel TurnKeys Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q B : R3} {σ : Bool → Bool}
variable {p : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}

def Fits (S : Sample R3 (some d)) (D H M : ℝ) (p : Finset S.label → R3) (T : Rows S.label Z n)
    (e : Z) (i : Fin n) : Tag → Prop
  | none => Wide S D M p T e i
  | some σ => T.rad p e i ≤ M * Travel.scale S D (T.X i e) ∧
    ∀ a, Runs S H (T.X i e) ((table S T).label e a) (σ a)

variable (A₀ : Scheme d M c K) (d₀ : Data S U D H M c p) (w : Gaps S.M p T V E L K)

include d₀ w in
theorem supply (l : e ∈ E) (i : Fin n) : ∃ a₀, Fits S D H M p T e i a₀ := by
  rcases le_total (M*Travel.scale S D (T.X i e)) (T.rad p e i) with b|b
  · exact ⟨none,b⟩
  choose σ ok using fun a => d₀.strides _ (w.next l i) _ (StationWalks.touched (seen w.toMarked) l i a)
  exact ⟨some σ,b,ok⟩

include A₀ d₀ w in
theorem common [Fintype Z] (size : Size Z h) (t : Fin (chosen A₀ h) ↪o Fin n)
    (pos : ∀ i, 0 < (t i).val) (a₀ : Tag) (fit : ∀ e ∈ E, ∀ i, Fits S D H M p T e (t i) a₀) :
    ThinAt V E (A₀.travel.cost L h + A₀.unitCost*L) := by
  cases a₀ with
  | none =>
    have u := A₀.angular (Nat.le_add_left A₀.steps _ :
      A₀.steps ≤ chosen A₀ h) (field d₀.input A₀.sizes w pos fit)
    exact Log.Cut.Overlap.Thin.mono u (Nat.le_add_left _ _)
  | some σ =>
    have u := SlowTurns.stages d₀ A₀.sizes (w.pick t)
      (fun _ l i => (fit _ l i).1) (σ:=σ) (fun _ l i => (fit _ l i).2)
      A₀.travel size (Nat.le_add_right _ _)
    exact Log.Cut.Overlap.Thin.mono u (Nat.le_add_right _ _)

end
end Voronoi.NormalRows
