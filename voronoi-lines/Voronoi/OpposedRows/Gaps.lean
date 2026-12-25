import Voronoi.OpposedRows.Box

/-!
# Local radius gaps along the same short walks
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

def Gaps (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z) :=
  ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
    ∀ i j, i < j → 16*S.r (T.X i e) ≤ S.r (T.X j z)

theorem Gaps.sub (g : Gaps T V E) (s : F ⊆ E) : Gaps T V F :=
  fun a _ l _ m => g a _ (s l) _ (s m)

theorem Gaps.walk (g : Gaps T V E) (p : Seen T V E L)
    (w : Walk V E x k y) (gap : i.val+k < j.val) :
    16*S.r (T.X i x) ≤ S.r (T.X j y) := by
  induction w generalizing j with
  | start m =>
    exact g false _ m _ m rfl _ _ (show i < j from gap)
  | @next k y z a t same m ih =>
    let l : Fin n := ⟨i.val+k+1,lt_trans gap j.isLt⟩
    have low : i.val+k < l.val := Nat.lt_succ_self _
    have high : l < j := gap
    refine (ih low).trans ?_
    linarith only [g a _ t.last _ m same _ _ high,S.positive_r _ (p.outer _ t.last l).mem]

def Spread (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z) :=
  ∀ ⦃x y⦄, Walk V E x 4 y → ∀ ⦃i j⦄, i < j → 16*S.r (T.X i x) ≤ S.r (T.X j y)

theorem Spread.sub (g : Spread T V E) (s : F ⊆ E) : Spread T V F :=
  fun _ _ c => g (c.sub s)

theorem pick (p : Signed T V E L σ) (w : Travel.Cap S U) (g : Gaps T V E)
    (many : StationWalks.span b 4 ≤ n) :
    ∃ t : Fin b ↪o Fin n, Ordered (T.pick t) V E U σ 4 ∧ Spread (T.pick t) V E := by
  obtain ⟨t,a,c⟩ := p.order w many
  refine ⟨t,a,fun _ _ h i j lt => g.walk (i:=t i) (j:=t j) p.toSeen h ?_⟩
  have v := c lt
  omega

end
end Voronoi.OpposedRows
