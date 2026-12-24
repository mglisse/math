import Voronoi.Homogeneous.Chains

/-!
# Simultaneous comparisons for a finite set of layers
-/

namespace Voronoi.Homogeneous

open Finset
open scoped Classical
noncomputable section

variable {α β ι : Type} {S T E F : Finset α} {R P : α → α → Prop}
variable {W J : Finset ι} {C : ι → α → α → Prop}
variable {m n h d b k i : ℕ} {a : Bool} {v : α → β} {V : Bool → α → β}
variable {e f g x y z : α}

/-- The indices in J are exactly the layers we use as chains.
On the remaining layers every pair is incomparable. -/
structure Pattern (C : ι → α → α → Prop) (W J : Finset ι) (T : Finset α) : Prop where
  sub : J ⊆ W
  chain : ∀ ⦃i⦄, i ∈ J → IsChain (C i) (T : Set α)
  anti : ∀ ⦃i⦄, i ∈ W → i ∉ J → IsAntichain (C i) (T : Set α)

theorem several (p : ∀ i ∈ W, Strict S (C i)) (size : m^(2^W.card) < S.card) :
    ∃ T ⊆ S, m < T.card ∧ ∃ J, Pattern C W J T := by
  induction W using Finset.induction_on generalizing m with
  | empty =>
    exact ⟨S,Subset.rfl,by simpa using size,∅,Subset.rfl,by simp,by simp⟩
  | @insert i W hi ih =>
    rw [card_insert_of_notMem hi,pow_succ',pow_mul] at size
    obtain ⟨F,u,t,J,q⟩ := ih (fun j l => p _ (mem_insert_of_mem l)) (m:=m^2) size
    obtain ⟨T,v,h,g⟩ := dichotomy ((p i (mem_insert_self ..)).sub u) t
    refine ⟨T,v.trans u,h,?_⟩
    have chain ⦃j⦄ (w : j ∈ J) : IsChain (C j) (T : Set α) :=
      IsChain.mono (coe_subset.mpr v) (q.chain w)
    have anti ⦃j⦄ (w : j ∈ W) (l : j ∉ J) : IsAntichain (C j) (T : Set α) :=
      fun _ a _ b ne => q.anti w l (v a) (v b) ne
    rcases g with g|g
    · refine ⟨insert i J,insert_subset_insert i q.sub,?_,?_⟩
      · intro j a
        rcases mem_insert.mp a with rfl|a
        · exact g
        exact chain a
      intro j a n
      rcases mem_insert.mp a with rfl|a
      · exact (n (mem_insert_self ..)).elim
      exact anti a fun k => n (mem_insert_of_mem k)
    refine ⟨J,q.sub.trans (subset_insert ..),chain,?_⟩
    intro j a n
    rcases mem_insert.mp a with rfl|a
    · exact g
    exact anti a n

theorem upto (p : ∀ i ∈ W, Strict S (C i)) (hw : W.card ≤ b)
    (size : (m+1)^(2^b) < S.card) :
    ∃ T ⊆ S, m+1 < T.card ∧ ∃ J, Pattern C W J T :=
  several p (lt_of_le_of_lt (Nat.pow_le_pow_right (by omega)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hw)) size)

end
end Voronoi.Homogeneous
