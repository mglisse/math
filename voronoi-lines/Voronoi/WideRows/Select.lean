import Voronoi.WideRows.Mesh

/-!
# The short displacement test for a large diameter
-/

namespace Voronoi.WideRows

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys TurnKeys GraphCopies PlaneCopies Tier RadialKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q : R3} {σ : Bool → Bool}
variable {I I' : Finset S.label} {l l' : S.label}
variable {p : Finset S.label → R3 × ℝ} {w : Finset S.label → ℝ} {Y : Z → R3}
variable {B η ε C : ℝ} {T' : CoreTable.Table S Z n}

def length (k n : ℕ) := k * (2*(n+1)) + 1

def cost (k n J : ℕ) := LocalTilt.price (length k n) k J

theorem select {u : R3 → Fin k} (g : Fine C u) (p : Guard.Wide C S)
    (test : RadialMoves.Test d L h b J ε) (pg : 2 ≤ G) (s : 16000 ≤ ε*G) :
    ShortTest S S.d h L (length k b) (cost k b J) G := by
  intro Z β _ n T V E Y size r many
  let f := Fin.castLEOrderEmb many
  have high : Fintype.card (Fin k) * (2*(b+1)) < length k b :=
    by rw [Fintype.card_fin]; exact Nat.lt_succ_self _
  unfold cost
  have z : ThinAt V E (LocalTilt.price (length k b) (Fintype.card (Fin k)) J) := by
    refine LocalTilt.layers (fun e i a => tag u T Y e (f i) = a) (fun _ _ _ => ⟨_,rfl⟩)
      (by omega : 0 < 2*(b+1)) high ?_
    intro F sub t a fit
    have q := r.restrict sub (t.trans f)
    have v := common g p q pg a fit
    obtain ⟨j,l⟩ := CoreTable.spaced (le_refl (2*(b+1)))
    exact test size (moves q v (by norm_num) (by linarith only [pg]) (by linarith only [s]) l)
      (Nat.le_succ b)
  rwa [Fintype.card_fin] at z

end
end Voronoi.WideRows
