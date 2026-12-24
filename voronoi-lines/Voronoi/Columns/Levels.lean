import Voronoi.Columns.Split

/-!
# The first logarithm and iteration over the list of depths
-/

namespace Voronoi.Columns

open Finset
open scoped Classical
noncomputable section

variable {α : Type} {S T : Finset α} {F G : ℕ → Finset α}
variable {a c : α} {m n h i j k l b r s t u v p q x y d A B : ℕ}

open Agreement Repetition

/-- Lists with at most h levels. Keep the price per symbol constant. -/
def Levels (s r : ℕ) :=
  ∃ (A : ℕ) (f : ℕ → ℕ), Bound r f ∧ ∀ h j : ℕ, j ≤ h → Budget s (2^j) A (f h)

theorem initial (r : ℕ) : Levels 0 r :=
  ⟨0,fun _ => 1,Bound.const _,fun _ _ _ => Budget.zero _⟩

theorem binary (l : Levels s 0) : Levels (s+1) 0 := by
  obtain ⟨B,f,g,w⟩ := l
  let A := 2*B*2+1
  refine ⟨A,_,(Bound.var.mul ((Bound.const 2).mul g)),?_⟩
  intro h j hj
  have v (i : ℕ) (hi : i ≤ h) : Budget (s+1) (2^i) A (i*(2*f h)) := by
    induction i with
    | zero =>
      apply (Budget.trivial _ _).weaken
      · simp [A]
      · exact Nat.zero_le _
    | succ i ih =>
      have t := Nat.le_of_succ_le hi
      have m := split (ih t) (w h i t) (Budget.trivial 2 (s+1))
        (by unfold A; omega) (z:=0) (by simp)
      rw [pow_succ',Nat.succ_mul i]
      simpa only [add_zero] using m
  exact (v j hj).weaken le_rfl (Nat.mul_le_mul_right _ hj)

theorem first (s : ℕ) : Levels s 0 := by
  induction s with
  | zero => exact initial _
  | succ s ih => exact binary ih

/-- Merge at a group size at least the crude cost per position.
Inside a group use the previous depth estimate for local symbols. -/
theorem deepen (l : Levels (s+1) r) (u : Levels s (r+1)) :
    Levels (s+1) (r+1) := by
  obtain ⟨D,g,pg,lo⟩ := l
  obtain ⟨B,f,pf,hi⟩ := u
  obtain ⟨C,w,pw,outer⟩ := first (s+1)
  let A := D + 2*B*C
  have v : Bound (r+1) (fun h => g (bits (w h))) := by
    simpa only [Nat.add_comm] using pg.comp pw.log
  refine ⟨A,_,(v.add ((Bound.const 2).mul pf)).add (Bound.const (2*B)),?_⟩
  intro h j hj
  let t := bits (w h)
  have bd : D ≤ A := Nat.le_add_right _ _
  rcases le_total j t with e|e
  · exact (lo t j e).weaken bd (by dsimp [t]; omega)
  have m := split ((lo t t le_rfl).weaken bd le_rfl) (hi h t (e.trans hj))
    (outer h (j-t) (Nat.sub_le _ _ |>.trans hj)) (Nat.le_add_left _ _)
    (z:=2*B) (by rw [mul_comm (2^t)]; exact Nat.mul_le_mul_left _ (bits_large _).le)
  rw [← pow_add,Nat.sub_add_cancel e] at m
  exact m

theorem levels (r s : ℕ) : Levels s r := by
  induction r generalizing s with
  | zero => exact first _
  | succ r ih =>
    induction s with
    | zero => exact initial _
    | succ s il => exact deepen (ih _) il

end
end Voronoi.Columns
