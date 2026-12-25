import Voronoi.LocalForks.Price
import Voronoi.SuffixRows.Trial

/-!
# Moving through at most three shared endpoints
-/

namespace Voronoi.LocalTrials

open Finset Endpoint Timeline LocalForks
open scoped Classical
noncomputable section

variable {ι α β γ δ : Type} {E V : Finset (δ × δ)} {A B C D : δ × δ}
variable {h n m r L : ℕ} {u : ι → ℕ} {o : Suffix.Role} {f : Suffix.Board ι α β γ}
variable {name : δ × δ → β} {v : δ → α} {q : δ → ι} {x : Fin h → δ × δ → ι}

theorem three (p : Patch V) (a : A ∈ V) (b : B ∈ V) :
    ∃ C ∈ V, ∃ D ∈ V, Meet A C ∧ Meet C D ∧ Meet D B := by
  obtain ⟨C,c,D,d,g,h⟩ := p
  rcases h A a with r|r <;> rcases h B b with t|t
  · exact ⟨C,c,C,c,r,self C,t.swap⟩
  · exact ⟨C,c,D,d,r,g,t.swap⟩
  · exact ⟨D,d,C,c,r,g.swap,t.swap⟩
  exact ⟨D,d,D,d,r,self D,t.swap⟩

theorem agree (p : Patch V) {F : δ × δ → α}
    (j : ∀ a z, (ContactOrder.values V F a z).card ≤ 1) (a : A ∈ V) (b : B ∈ V) :
    F A = F B := by
  have one ⦃X⦄ (w : X ∈ V) ⦃Y⦄ (t : Y ∈ V) (g : Meet X Y) : F X = F Y := by
    obtain ⟨s,r⟩ := g
    apply card_le_one.mp (j s (side s X)) _ (ContactOrder.value w F s) _
    rw [r]
    exact ContactOrder.value t _ _
  obtain ⟨C,c,D,d,x,y,z⟩ := three p a b
  exact (one a c x).trans ((one c d y).trans (one d b z))

end
end Voronoi.LocalTrials
