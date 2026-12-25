import Voronoi.SlowTurns.Visits

/-!
# Traversing the selected rows in decreasing order of key distance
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

def backward (S : Sample R3 (some d)) (T : Rows S.label Z n) : CoreTable.Table S Z n :=
  ⟨T.l,T.C,fun i => T.X i.rev⟩

variable (d₀ : Data S U D H M c p) (s : Sizes M c K) (w : Gaps S.M p T V E L K)
variable (low : ∀ e ∈ E, ∀ i, T.rad p e i ≤ M*Travel.scale S D (T.X i e))
    (ok : ∀ e ∈ E, ∀ i a, Runs S H (T.X i e) ((table S T).label e a) (σ a))
include d₀ s w low

theorem gaps : OpposedRows.Gaps (backward S T) V E := by
  intro a e m z l eq i j lt
  have v := rise d₀.input s w m l eq (Fin.rev_lt_rev.mpr lt) (low _ m _)
  change 16*S.r (T.X i.rev e) ≤ S.r (T.X j.rev z)
  linarith only [v,S.positive_r _ (w.next m i.rev)]

include ok in
theorem signed : StationWalks.Signed (backward S T) V E L σ := by
  have a := seen w.toMarked
  refine ⟨⟨a.copies,a.core,fun _ l i => a.outer _ l i.rev⟩,?_⟩
  intro o e m z l eq i j lt
  exact advance d₀ s w m l eq (Fin.rev_lt_rev.mpr lt) (low _ m _) (ok _ m _ o)

end
end Voronoi.SlowTurns
