import Voronoi.Repetition.Alternation

/-!
# A bounded rank increasing toward at least one child
-/

namespace Voronoi.Repetition

open Finset Timeline
open scoped Classical
noncomputable section

variable {α β ι : Type} [Fintype α] [LinearOrder ι]
variable {A : α × α → Finset ι} {E F : Finset (α × α)} {P : α → Finset ι}
variable {T S U : Finset ι} {v w z : List Bool} {a c : Bool}
variable {b d h i j k l m n p q r s t D B X Y : ℕ}

variable {H G L R L' R' : Finset ℕ}
variable {J Xs Ys : Bool → Finset ℕ}

/-- The first three counters handle zero, one or two inexpensive
endpoints. The fourth handles both endpoints simultaneously. -/
def rank (b : ℕ) (H L R : Finset ℕ) :=
  min H.card b + min L.card b + min R.card b + turns b L R

theorem rank_bound (b : ℕ) (H L R : Finset ℕ) : rank b H L R ≤ 5*b := by
  have g := (turns_spec b L R).1
  unfold rank
  omega

theorem rank_mono (b : ℕ) (g : H ⊆ G) (l : L ⊆ L') (r : R ⊆ R') :
    rank b H L R ≤ rank b G L' R' := by
  have a := card_le_card g
  have d := card_le_card l
  have e := card_le_card r
  have z := turns_mono b l r
  unfold rank
  omega

theorem rank_lt (g : H ⊆ G) (l : L ⊆ L') (r : R ⊆ R')
    (p : (H.card < b ∧ H.card < G.card) ∨ (L.card < b ∧ L.card < L'.card) ∨
      (R.card < b ∧ R.card < R'.card) ∨ turns b L R < turns b L' R') :
    rank b H L R < rank b G L' R' := by
  have a := card_le_card g
  have d := card_le_card l
  have e := card_le_card r
  have z := turns_mono b l r
  unfold rank
  omega

theorem new_entry (m : t ∈ G) (s : H ⊆ G) (p : ∀ i ∈ H, i < t) :
    H.card < G.card :=
  card_lt_card ((ssubset_iff_of_subset s).mpr ⟨t,m,fun u => (p _ u).false⟩)

/-- At each endpoint either all the earlier splits can be used, or
one outgoing step extends the list of light splits. In each of the
four cases, saturation of the relevant counter would pay for the node. -/
theorem rank_step (tall : t ≤ h) (prior : ∀ i ∈ H, i < t)
    (l : L ⊆ H) (r : R ⊆ H)
    (sub : ∀ a, H ⊆ J a) (sl : ∀ a, L ⊆ Xs a) (sr : ∀ a, R ⊆ Ys a)
    (g : ∀ a, t ∈ J a)
    (x : H ⊆ L' ∨ (L ⊆ L' ∧ ∃ a, t ∈ Xs a))
    (y : H ⊆ R' ∨ (R ⊆ R' ∧ ∃ a, t ∈ Ys a))
    (unpaid : ¬Pass b H (extendCuts h L') (extendCuts h R')) :
    ∃ a, rank b H L R < rank b (J a) (Xs a) (Ys a) := by
  have z : ∀ i ∈ H, i ≤ h := fun _ p => (prior _ p).le.trans tall
  have vl : ∀ i ∈ L, i < t := fun _ p => prior _ (l p)
  have vr : ∀ i ∈ R, i < t := fun _ p => prior _ (r p)
  rcases x with cx | ⟨cx,a,ma⟩ <;> rcases y with cy | ⟨cy,c,mc⟩
  · have u := lt_of_not_ge (fun d => unpaid (pass_subset z Subset.rfl cx cy d))
    exact ⟨false,rank_lt (sub _) (sl _) (sr _)
      (.inl ⟨u,new_entry (g _) (sub _) prior⟩)⟩
  · have u := lt_of_not_ge (fun d => unpaid (pass_subset z r (r.trans cx) cy d))
    exact ⟨c,rank_lt (sub c) (sl c) (sr c)
      (.inr (.inr (.inl ⟨u,new_entry mc (sr _) vr⟩)))⟩
  · have u := lt_of_not_ge (fun d => unpaid (pass_subset z l cx (l.trans cy) d))
    exact ⟨a,rank_lt (sub a) (sl a) (sr a)
      (.inr (.inl ⟨u,new_entry ma (sl _) vl⟩))⟩
  · have u : turns b L R < 2*b := by
      obtain ⟨p,v⟩ := turns_spec b L R
      exact p.lt_of_ne fun e => unpaid (pass_alternating (e ▸ v) z l r cx cy)
    by_cases next : turns b L R % 2 = 0
    · exact ⟨a,rank_lt (sub a) (sl a) (sr a) (.inr (.inr (.inr
        (turns_step u vl vr (by rw [if_pos next]; exact ma) (sl _) (sr _)))))⟩
    · exact ⟨c,rank_lt (sub c) (sl c) (sr c) (.inr (.inr (.inr
        (turns_step u vl vr (by rw [if_neg next]; exact mc) (sl _) (sr _)))))⟩

end
end Voronoi.Repetition
