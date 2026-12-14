import Voronoi.Log.OrderData

/-!
# Covering a list by repeatedly taking a fixed fraction
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}

variable {S T E : Finset α} {P : α → β → Prop}

/-- At most n entries and at most r uncovered elements. -/
def Cover (S : Finset α) (P : α → β → Prop) (n r : ℕ) : Prop :=
  ∃ A : Finset α, ∃ B : Finset β, A.card ≤ r ∧ B.card ≤ n ∧
    ∀ x ∈ S, x ∈ A ∨ ∃ b ∈ B, P x b

namespace Cover

theorem small (P : α → β → Prop) (n : ℕ) (size : S.card ≤ r) : Cover S P n r :=
  ⟨S,∅,size,by simp,fun _ h => .inl h⟩

theorem grow (s : Cover S P n r) (le : n ≤ m) : Cover S P m r := by
  obtain ⟨A,B,a,b,w⟩ := s
  exact ⟨A,B,a,b.trans le,w⟩

theorem step (s : Cover (S \ T) P n r)
    (b : β) (keep : ∀ x ∈ T, P x b) : Cover S P (n+1) r := by
  obtain ⟨A,B,a,c,w⟩ := s
  refine ⟨A,insert b B,a,(card_insert_le _ _).trans (by omega),?_⟩
  intro x hx
  by_cases h : x ∈ T
  · exact .inr ⟨_,mem_insert_self _ _,keep x h⟩
  · exact (w x (mem_sdiff.mpr ⟨hx,h⟩)).imp_right fun ⟨d,m,q⟩ =>
      ⟨d,mem_insert_of_mem m,q⟩

theorem geometric (dpos : 0 < d) (rpos : 0 < r)
    (find : ∀ S ⊆ E, r < S.card → ∃ T ⊆ S, S.card ≤ d * T.card ∧
      ∃ b : β, ∀ x ∈ T, P x b) :
    ∀ S ⊆ E, S.card ≤ 2^h → Cover S P (d*h) r := by
  induction h with
  | zero =>
    intro S _ hs
    exact small _ _ (by simpa using hs.trans (show 2^0 ≤ r by simpa using rpos))
  | succ h ih =>
    have round (k : ℕ) : ∀ S ⊆ E, d * S.card ≤ d*2^h + k*2^h → Cover S P (d*h+k) r := by
      induction k with
      | zero =>
        intro S sub hs
        simp only [zero_mul,add_zero] at hs ⊢
        exact ih S sub (Nat.le_of_mul_le_mul_left hs dpos)
      | succ k loop =>
        intro S sub hs
        by_cases few : S.card ≤ r
        · exact small _ _ few
        by_cases low : S.card ≤ 2^h
        · exact (ih S sub low).grow (by omega)
        obtain ⟨T,ts,gain,b,good⟩ := find S sub (by omega)
        have eq := congrArg (fun m => d*m) (card_sdiff_add_card_eq_card ts)
        simp only [Nat.mul_add] at eq
        rw [Nat.succ_mul] at hs
        exact (loop _ (sdiff_subset.trans sub) (by omega)).step b good
    intro S sub hs
    rw [Nat.mul_succ]
    exact round d S sub ((Nat.mul_le_mul_left d hs).trans (by rw [pow_succ]; exact le_of_eq (by ring)))

/-- If every sufficiently large subset has one element with a
certificate, all but a small exceptional set have certificates. -/
theorem defects (Q : α → Prop) (find : ∀ T ⊆ S, n ≤ T.card → ∃ e ∈ T, Q e) :
    ∃ B : Finset α, B.card ≤ n ∧ ∀ e ∈ S, e ∈ B ∨ Q e := by
  let B := S.filter fun e => ¬Q e
  have few : B.card < n := by
    by_contra! h
    obtain ⟨e,he,q⟩ := find B (filter_subset _ _) h
    exact (mem_filter.mp he).2 q
  exact ⟨B,few.le,fun e he => or_iff_not_imp_right.mpr fun h => mem_filter.mpr ⟨he,h⟩⟩

end Cover

end Voronoi.Log
