import Voronoi.Medians.Bound
import Voronoi.Departure.Often

/-!
# Sets of edges covered by two incident edges
-/

namespace Voronoi.LocalForks

open Finset Endpoint Timeline AngularCount Medians Reach Departure
open scoped Classical
noncomputable section

variable {α γ : Type} {E V : Finset (γ × γ)} {L : γ → α} {M k n m : ℕ}
variable {s : Bool} {A B C D : γ × γ} {X : Fin n → α → ℝ}
variable {R : Fin n → γ × γ → γ × γ → Prop}

def Meet (A B : γ × γ) := ∃ s, side s A = side s B

theorem self (A : γ × γ) : Meet A A := ⟨false,rfl⟩
theorem Meet.swap (x : Meet A B) : Meet B A :=
  x.elim fun s e => ⟨s,e.symm⟩

/-- All four edges in a fork can be compared on one of these sets.
No hypothesis concerns the diameter of the entire graph. -/
def Patch (V : Finset (γ × γ)) :=
  ∃ C ∈ V, ∃ D ∈ V, Meet C D ∧ ∀ A ∈ V, Meet A C ∨ Meet A D

theorem Patch.some (p : Patch V) : V.Nonempty := p.imp (fun _ x => x.1)

theorem Patch.pair (a : Meet A B) : Patch {A,B} := by
  refine ⟨A,by simp,B,by simp,a,?_⟩
  intro x h
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl
  · exact .inl (self _)
  exact .inr (self _)

theorem Patch.four (a : Meet A C) (b : Meet B D) (c : Meet C D) : Patch {A,B,C,D} := by
  refine ⟨C,by simp,D,by simp,c,?_⟩
  intro x h
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact .inl a
  · exact .inr b
  · exact .inl (self _)
  exact .inr (self _)

end
end Voronoi.LocalForks
