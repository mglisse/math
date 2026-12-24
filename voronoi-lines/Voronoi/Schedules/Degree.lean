import Voronoi.Schedules.Forest

/-!
# Counting edges by removing leaves
-/

namespace Voronoi.Schedules

open Finset
open scoped Classical
noncomputable section

variable {X Y Z W : Type} {E : X → Y → Prop} {S : Finset X} {T : Finset Y}

theorem Forest.bound (h : Forest E) (p : 0 < S.card + T.card) :
    size E S T < S.card + T.card := by
  induction n : S.card + T.card using Nat.strong_induction_on generalizing S T with
  | h n ih =>
    rw [← n]
    rcases S.eq_empty_or_nonempty with rfl|u
    · simpa [size] using p
    rcases T.eq_empty_or_nonempty with rfl|v
    · simpa [size] using p
    by_cases cl : ∀ x ∈ S, Two T (E x)
    · have low : ¬ ∀ y ∈ T, Two S (fun x => E x y) := h S T v cl
      push Not at low
      obtain ⟨y,a,z⟩ := low
      have g := le_of_not_gt (mt degree_two.mpr z)
      have k := card_erase_add_one a
      have b := ih (S.card + (T.erase y).card) (by omega) (S:=S) (T:=T.erase y)
        (by have := card_pos.mpr u; omega) rfl
      rw [reverse_size] at b ⊢
      have eq := add_sum_erase T (fun y => (S.filter fun x => E x y).card) a
      change (S.filter fun x => E x y).card + size (flip E) (T.erase y) S = size (flip E) T S at eq
      omega
    · push Not at cl
      obtain ⟨x,a,z⟩ := cl
      have g := le_of_not_gt (mt degree_two.mpr z)
      have k := card_erase_add_one a
      have b := ih ((S.erase x).card + T.card) (by omega) (S:=S.erase x) (T:=T)
        (by have := card_pos.mpr v; omega) rfl
      have eq := add_sum_erase S (fun x => (T.filter (E x)).card) a
      change (T.filter (E x)).card + size E (S.erase x) T = size E S T at eq
      omega

theorem large_size (h : ∀ x ∈ S, Two T (E x)) : 2 * S.card ≤ size E S T := by
  calc
    _ = ∑ _x ∈ S, 2 := by simp [Nat.mul_comm]
    _ ≤ _ := sum_le_sum fun x a => degree_two.mp (h x a)

end
end Voronoi.Schedules
