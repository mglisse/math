import Voronoi.Forks.Tree

/-!
# Labeling the vertices of a complete binary tree
-/

namespace Voronoi.Forks

open Finset Exponent
open scoped Classical
noncomputable section

variable {ι : Type} {M N : Finset (Finset ι)} {i j k : Finset ι}
variable {Q : Finset ι → ι → R3} {d t : Finset ι → ℝ} {K : ℝ} {n m : ℕ}

theorem Deep.words (a : Deep K M Q d t n i) :
    ∃ f : List Bool → Finset ι, f [] = i ∧
      (∀ w : List Bool, w.length ≤ n → f w ∈ M) ∧
      ∀ w : List Bool, w.length < n → Local.Fork K Q d t
        (f w) (f (w ++ [false])) (f (w ++ [true])) := by
  induction n generalizing i with
  | zero =>
    exact ⟨fun _ => i,rfl,fun _ _ => a.mem,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    obtain ⟨mi,j,k,x,b,c⟩ := a
    obtain ⟨g,eg,m,fg⟩ := ih b
    obtain ⟨h,eh,u,fh⟩ := ih c
    let f : List Bool → Finset ι
      | [] => i
      | false::w => g w
      | true::w => h w
    refine ⟨f,rfl,?_,?_⟩
    · rintro (_|⟨(_|_),w⟩) l
      · exact mi
      · exact m _ (Nat.le_of_succ_le_succ l)
      exact u _ (Nat.le_of_succ_le_succ l)
    rintro (_|⟨(_|_),w⟩) l
    · change Local.Fork K Q d t i (g []) (h [])
      rwa [eg,eh]
    · exact fg _ (Nat.lt_of_succ_lt_succ l)
    exact fh _ (Nat.lt_of_succ_lt_succ l)

end
end Voronoi.Forks
