import Voronoi.Inspections.Timings

/-!
# A lower bound for two independent rules proposing cuts
-/

namespace Voronoi.Inspections

open Finset Schedules
open scoped Classical
noncomputable section

variable {A F X Y : Type} {m i j n t B M r d s : ℕ}
variable {p : Plan A F m} {u v w : A × F}

open Agreement

/-- Lists containing at most n markers, all at most M. -/
def ListAt (n M : ℕ) (Z : Finset ℕ) := Z.card ≤ n ∧ ∀ z ∈ Z, z ≤ M

/-- The two roles may use different rules. No restriction is placed on
the actual numbers proposed as cuts. -/
def Rule (n M B : ℕ) :=
  ∃ C D : Finset ℕ → Finset ℕ,
    (∀ Z, ListAt n M Z → (C Z).card ≤ B) ∧
    (∀ Z, ListAt n M Z → (D Z).card ≤ B) ∧
    ∀ Z W, ListAt n M Z → ListAt n M W →
      ∀ f, Rising n f → Alternate n Z W f → Agreed n f (C Z) (D W)

theorem needed [Fintype A] [Fintype F] (p : Plan A F m) (pos : 0 < Fintype.card (A × F))
    (h : n+2 ≤ m) (b : ∀ v i, p.visit v i ≤ M) (l : Rule n M B) :
    Fintype.card A ≤ 2*B := by
  obtain ⟨C,D,x,y,g⟩ := l
  have yes (v) : ListAt n M (entries p v n) := by
    refine ⟨card_image_le.trans (card_range _).le,?_⟩
    intro z a
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    exact b _ _
  refine expensive p pos (fun u => C (entries p (partner p u) n))
    (fun v => D (entries p v n)) (fun _ => x _ (yes _)) (fun _ => y _ (yes _)) ?_
  intro u v a
  exact inside a h (g _ _ (yes _) (yes _) _ (rising a h) (alternate p u v n))

end
end Voronoi.Inspections
