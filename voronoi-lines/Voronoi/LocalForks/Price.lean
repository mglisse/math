import Voronoi.LocalForks.Compare

/-!
# A weighted estimate using a separate order for each small patch
-/

namespace Voronoi.LocalForks

open Finset Endpoint Timeline AngularCount Medians Reach Departure
open scoped Classical
noncomputable section

variable {α γ : Type} {E V : Finset (γ × γ)} {L : γ → α} {M k n m : ℕ}
variable {s : Bool} {A B C D : γ × γ} {X : Fin n → α → ℝ}
variable {R : Fin n → γ × γ → γ × γ → Prop}

theorem star (x : ∀ F ⊆ E, Patch F → Multiplicity F L M) :
    Multiplicity E L M := by
  intro s j i
  let V := E.filter fun A => side s A = j ∧ L (side (!s) A) = i
  change V.card ≤ _
  rcases V.eq_empty_or_nonempty with z|⟨A,h⟩
  · simp [z]
  have p : Patch V :=
    ⟨A,h,A,h,self A,fun B m => .inl ⟨s,(mem_filter.mp m).2.1.trans (mem_filter.mp h).2.1.symm⟩⟩
  apply le_trans _ (x V (filter_subset _ _) p s j i)
  apply card_le_card
  exact fun B q => mem_filter.mpr ⟨q,(mem_filter.mp q).2⟩

def length (k : ℕ) := width k + width k

def price (M k : ℕ) := cost M (length k) (width k)

/-- The comparisons R may vary with the two edges. Each chart only
has to respect them up to one loss for each pair it contains. -/
theorem bound [Fintype γ] {R : Fin (length k) → γ × γ → γ × γ → Prop}
    (total : ∀ i, ∀ C ∈ E, ∀ D ∈ E, side (!s) C = side (!s) D → R i C D ∨ R i D C)
    (test : ∀ F ⊆ E, Patch F → Multiplicity F L M ∧ Check F L s R k) :
    Cheap E (price M k) := by
  have a := star (fun F y p => (test F y p).1)
  exact reserve a le_rfl total (fun t _ y => single a (fun F u p => (test F u p).2) t y)

end
end Voronoi.LocalForks
