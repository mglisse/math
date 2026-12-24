import Voronoi.Medians.Fork

/-!
# Two comparisons at a median step
-/

namespace Voronoi.Medians

open Finset Endpoint Timeline AngularCount
open scoped Classical
noncomputable section

variable {α γ : Type} {E V : Finset (γ × γ)} {L : γ → α} {M k n m : ℕ}
variable {s : Bool} {A B C D : γ × γ} {X : Fin n → α → ℝ}

open Reach

def Reserve (E : Finset (γ × γ)) (L : γ → α) (s : Bool)
    (X : Fin n → α → ℝ) (C : γ × γ) : Prop :=
  ∃ A ∈ E, side (!s) A = side (!s) C ∧ L (side s A) ≠ L (side s C) ∧
    ∀ i, X i (L (side s A)) ≤ X i (L (side s C))

theorem halves (h : AffineOrder X) (b : 2*m+1 ≤ n) (x y : α) :
    (∃ d, ∀ i, X (half b d i) x ≤ X (half b d i) y) ∨
    (∃ d, ∀ i, X (half b d i) y ≤ X (half b d i) x) :=
  (le_total (X (middle b) x) (X (middle b) y)).imp (persists h b) (persists h b)

theorem reserve (h : AffineOrder X) (b : 2*m+1 ≤ n) (v : C ∈ E) (w : D ∈ E)
    (g : side (!s) C = side (!s) D) (t : L (side s C) ≠ L (side s D)) :
    (∃ d, Reserve E L s (X ∘ half b d) C) ∨ (∃ d, Reserve E L s (X ∘ half b d) D) := by
  rcases halves h b (L (side s C)) (L (side s D)) with ⟨d,r⟩|⟨d,r⟩
  · exact .inr ⟨d,C,v,g,t,r⟩
  · exact .inl ⟨d,D,w,g.symm,t.symm,r⟩

theorem fork (v : C ∈ E) (w : D ∈ E) (u : Reserve E L s X C) (r : Reserve E L s X D)
    (g : side s C = side s D) (t : L (side (!s) C) ≠ L (side (!s) D))
    (p : Fin m ↪o Fin n)
    (a : ∀ i, X (p i) (L (side (!s) C)) ≤ X (p i) (L (side (!s) D))) :
    ∃ A B, Fork E L s (X ∘ p) A B C D := by
  obtain ⟨A,i,j,k,l⟩ := u
  obtain ⟨B,e,f,z,q⟩ := r
  rw [← g] at z q
  exact ⟨A,B,i,e,v,w,j,f,g,k,z,t,fun i => l (p i),fun i => q (p i),a⟩

end
end Voronoi.Medians
