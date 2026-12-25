import Voronoi.OpposedRows.Ends

/-!
# Combining equal and opposite signs
-/

namespace Voronoi.OpposedRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression Towers LocalLists StationWalks ContactOrder
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F H W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N O P Q B : R3} {t : Fin b ↪o Fin n} {σ : Bool → Bool}
variable {f : Frame R3} {I I' : Finset S.label} {l l' : S.label}

variable {R : TestGraph S 0} {z₀ : R.edge → Z}

open Tier

/-- Only the branch with opposite signs will require high centers
and a gap in radii. -/
structure Plan (d : ℕ) where
  length : ℕ → ℕ
  cost : ℕ → ℕ → ℕ
  pos : ∀ h, 0 < length h
  poly : Rate .height 0 length
  single : ∀ L, Rate .height 1 (cost L)
  pay : ∀ {S : Sample R3 (some d)} {Z β : Type} [Fintype Z] {L n h : ℕ}
    {T : Table S Z n} {V : Bool → Z → β} {E : Finset Z} {σ : Bool → Bool} {U : R3},
    Signed T V E L σ → Travel.Cap S U → LocalKeys.Size Z h → length h ≤ n →
    (σ true ≠ σ false → (∃ D, High S U D) ∧ Gaps T V E) → ThinAt V E (cost L h)

theorem plan (d : ℕ) : Nonempty (Plan d) := by
  obtain ⟨b,_,g⟩ := graph d
  obtain ⟨m,paths⟩ := LinearSlice.finite_paths
  refine ⟨⟨fun h => StationWalks.need d m h + b,
    fun L h => StationWalks.bill d m L h + fee L,
    fun _ => Nat.add_pos_left (StationWalks.need_pos _ _ _) _,
    (need_rate _ d m).add (.const b),fun L => (bill_rate _ d m L).add (.const _),?_⟩⟩
  intro S Z β _ L n h T V E σ U p u size many high
  by_cases same : σ true = σ false
  · exact Log.Cut.Overlap.Thin.mono (p.equal u same size paths (Nat.le_of_add_right_le many))
      (Nat.le_add_right _ _)
  obtain ⟨⟨D,a⟩,q⟩ := high same
  exact Log.Cut.Overlap.Thin.mono (g p a q same (Nat.le_of_add_left_le many)) (Nat.le_add_left _ _)

end
end Voronoi.OpposedRows
