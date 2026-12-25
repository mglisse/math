import Voronoi.TipRows.Uniform

/-!
# A fixed number of observations if one contact stays near the anchor
-/

namespace Voronoi.TipRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps PinnedRows TipView
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {s : Fin m ↪o Fin n}

def PinnedTest (d : ℕ) (K H : ℝ) (b : ℕ) (J : ℕ → ℕ) :=
  ∀ {S : Sample R3 (some d)} {Z β : Type} {E : Finset Z} {V : Bool → Z → β} {n L}
    {T : Table S Z n} {Y : Z → R3} {G : ℝ}, b ≤ n → H ≤ G →
      PinnedRows.Fan T V E L Y K G → ThinAt V E (J L)

theorem both (d : ℕ) (big : 100 ≤ K) :
    ∃ H b J, 1 ≤ H ∧ 0 < b ∧ PinnedTest d K H b J := by
  obtain ⟨μ,H,b,J,pm,sm,pb,small⟩ := SmallTurns.graph d big
  obtain ⟨H',b',J',large⟩ := uniform d big pm sm
  let m := b+b'
  let n₀ := Fintype.card Bool*m+1
  refine ⟨max 1 (max H H'),n₀,
    fun L => LocalTilt.price n₀ (Fintype.card Bool) (J*L+J' L),
    le_max_left _ _,Nat.succ_pos _,?_⟩
  intro S Z β E V n L T Y G many high p
  let t := Fin.castLEOrderEmb many
  have pos : 0 < m := Nat.add_pos_left pb _
  have supply : ∀ e ∈ E, ∀ i, ∃ a : Bool, Small T Y e (t i) μ ↔ a = true := by
    intro e _ i
    by_cases v : Small T Y e (t i) μ
    · exact ⟨true,iff_of_true v rfl⟩
    exact ⟨false,iff_of_false v Bool.false_ne_true⟩
  refine LocalTilt.layers _ supply pos (show Fintype.card Bool*m < n₀ from Nat.lt_succ_self _) ?_
  intro F sub s a fit
  have fan := p.restrict sub (s.trans t)
  have f := max_le_iff.mp (max_le_iff.mp high).2
  cases a
  · exact Log.Cut.Overlap.Thin.mono
      (large (Nat.le_add_left _ _) f.2 fan (fun _ u i v => Bool.false_ne_true ((fit _ u i).mp v)))
      (Nat.le_add_left _ _)
  exact Log.Cut.Overlap.Thin.mono
    (small (Nat.le_add_right _ _) f.1 fan (fun _ u i => (fit _ u i).mpr rfl)) (Nat.le_add_right _ _)

end
end Voronoi.TipRows
