import Voronoi.StationWalks.Transfer

/-!
# Two rows per change of edge
-/

namespace Voronoi.StationWalks

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression Towers
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F H W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N O P Q B : R3} {t : Fin b ↪o Fin n} {σ : Bool → Bool}

theorem Signed.walk (p : Signed T V E L σ) (w : Travel.Test S U)
    (u : Walk V E x k y) (start : 0 < i.val)
    (gap : i.val+2*k+1 < j.val) (b c : Bool) :
    Travel.read U (σ c) (contact T i x b) < Travel.read U (σ c) (contact T j y c) := by
  induction u generalizing j with
  | start m =>
    exact p.across w (a:=false) m m rfl start gap b c
  | @next k y z a t same m ih =>
    let l : Fin n := ⟨i.val+2*k+2,by omega⟩
    have low : i.val+2*k+1 < l.val := Nat.lt_succ_self _
    have high : l.val+1 < j.val := by dsimp [l]; omega
    exact (ih low).trans (p.across w t.last m same (by dsimp [l]; omega) high c c)

def Ordered (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z) (U : R3)
    (σ : Bool → Bool) (k : ℕ) :=
  ∀ ⦃x y⦄, Walk V E x k y → ∀ ⦃i j⦄, i < j → ∀ b c,
    Travel.read U (σ c) (contact T i x b) < Travel.read U (σ c) (contact T j y c)

theorem Ordered.sub (p : Ordered T V E U σ k) (s : F ⊆ E) : Ordered T V F U σ k :=
  fun _ _ g => p (g.sub s)

end
end Voronoi.StationWalks
