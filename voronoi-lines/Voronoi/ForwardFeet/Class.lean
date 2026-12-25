import Voronoi.ForwardFeet.Escape

/-!
# Counting the two kinds of useful steps
-/

namespace Voronoi.ForwardFeet

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable ContactOrder
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N : R3} {t : Fin b ↪o Fin n}
variable {c₀ σ ξ : ℝ} {a₁ a₂ : Bool} {B : R3}

theorem count_steps {A B : Fin n → Prop}
    (p : ∀ ⦃i j⦄, i < j → ¬B i → ¬B j → A i) :
    n ≤ (univ.filter A).card + (univ.filter B).card + 1 := by
  let W := univ.filter (fun i => ¬B i ∧ ¬A i)
  have size : W.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i m j g
    obtain ⟨_,u,v⟩ := mem_filter.mp m
    obtain ⟨_,w,z⟩ := mem_filter.mp g
    rcases lt_trichotomy i j with l|l|l
    · exact (v (p l u w)).elim
    · exact l
    exact (z (p l w u)).elim
  have v : univ ⊆ univ.filter A ∪ univ.filter B ∪ W := by
    intro i m
    by_cases h : B i
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨m,h⟩))
    by_cases a : A i
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨m,a⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨m,h,a⟩)
  conv_lhs => rw [← Fintype.card_fin n,← card_univ]
  exact (card_le_card v).trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) size))

theorem cases_of_short (q : Valid T V E L K) (g : Scale c η)
    (h : 1 ≤ η*K) (p : Short T E η) (u : b+m ≤ n) (l : e ∈ E) :
    b ≤ (univ.filter (LocalTilt.SmallAt T c e)).card ∨
    m ≤ (univ.filter (Large T c e)).card := by
  have v := count_steps (A:=LocalTilt.SmallAt T c e) (B:=Large T c e)
    (fun _ _ => small_before q g h p l)
  omega

end
end Voronoi.ForwardFeet
