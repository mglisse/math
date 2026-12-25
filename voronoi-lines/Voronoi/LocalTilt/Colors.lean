import Voronoi.CoreTable.Test

/-!
# Choosing a role pair and a common set of layers
-/

namespace Voronoi.LocalTilt

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable StarTriples Compression ShiftAngles NearAxes
open scoped Classical
noncomputable section

variable {d n m b h L J : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}
variable {p : Polar.Parameters R3 h} {t : Fin m ↪o Fin n}
variable {M D k : ℕ} {Y : Exposure.Layout S} {B : R3}

open Log.Cut.Overlap (Thin)

theorem by_labels (ne : ∀ e ∈ E, S.color (T.l e).1 ≠ S.color (T.l e).2)
    (test : ∀ F ⊆ E, ∀ {r s}, r ≠ s → Colors T F r s → ThinAt V F J) :
    ThinAt V E (16*J) := by
  let W := (univ : Finset (Fin (S.k+2) × Fin (S.k+2))).filter fun y => y.1 ≠ y.2
  let F (a : Fin (S.k+2) × Fin (S.k+2)) :=
    E.filter fun e => S.color (T.l e).1 = a.1 ∧ S.color (T.l e).2 = a.2
  have sm : W.card ≤ 16 := by
    refine (card_filter_le _ _).trans ?_
    rw [card_univ,Fintype.card_prod,Fintype.card_fin]
    have h : S.k+2 ≤ 4 := Nat.add_le_add_right S.small 2
    exact Nat.mul_le_mul h h
  refine Thin.mono (Thin.cover (L:=W) F (fun _ _ => filter_subset _ _) ?_ ?_)
    (Nat.mul_le_mul_right J sm)
  · intro e m
    exact ⟨(S.color (T.l e).1,S.color (T.l e).2),
      mem_filter.mpr ⟨mem_univ _,ne e m⟩,mem_filter.mpr ⟨m,rfl,rfl⟩⟩
  intro i mi
  exact test _ (filter_subset _ _) (mem_filter.mp mi).2 fun e h => (mem_filter.mp h).2

theorem by_roles (q : Valid T V E L K)
    (test : ∀ F ⊆ E, ∀ {r s}, r ≠ s → Colors T F r s → ThinAt V F J) :
    ThinAt V E (16*J) := 
  by_labels (T:=T) (fun _ h => (q.core _ h).ne_color) test

def price (n D J : ℕ) := 2^n * D * J

theorem layers {γ : Type} [Fintype γ] (P : Z → Fin n → γ → Prop)
    (w : ∀ e ∈ E, ∀ i, ∃ a, P e i a) (l : 0 < b) (sz : Fintype.card γ * b < n)
    (test : ∀ F ⊆ E, ∀ t : Fin b ↪o Fin n, ∀ a, (∀ e ∈ F, ∀ i, P e (t i) a) →
      ThinAt V F J) :
    ThinAt V E (price n (Fintype.card γ) J) := by
  have high : Fintype.card γ * (b-1) + 0 < (univ : Finset (Fin n)).card := by
    rw [card_univ,Fintype.card_fin,add_zero]
    exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_lt sz
  have small : ThinAt V E (2^Fintype.card (Fin n)*Fintype.card γ*J) := by
    refine Compression.group P ?_ high ?_
    · intro e m U _ pos
      obtain ⟨i,u⟩ := card_pos.mp pos
      exact ⟨_,u,w e m i⟩
    intro F sub U _ many a ok
    obtain ⟨A,u,eq⟩ := le_card_iff_exists_subset_card.mp (show b ≤ U.card by omega)
    exact test F sub (A.orderEmbOfFin eq) a fun e m i => ok e m _ (u (orderEmbOfFin_mem A eq i))
  rwa [Fintype.card_fin] at small

end
end Voronoi.LocalTilt
