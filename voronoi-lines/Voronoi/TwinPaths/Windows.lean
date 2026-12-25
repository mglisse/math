import Voronoi.Spines.Segment

/-!
# Disjoint windows in two simultaneous lists
-/

namespace Voronoi.TwinPaths

open Finset Agreement Synchrony
open scoped Classical
noncomputable section

variable {a b c d i j k l r s t u n m h p q H K M N : ℕ}
variable {f g x y : ℕ → ℕ} {R S : ℕ → ℕ → Prop}

def Select (n k : ℕ) (R : ℕ → ℕ → Prop) : Prop :=
  ∃ u v : Fin k → ℕ, (∀ i, u i < v i ∧ v i < n ∧ R (u i) (v i)) ∧
    ∀ i j, i < j → v i < u j

theorem Select.empty (n : ℕ) (R : ℕ → ℕ → Prop) : Select n 0 R :=
  ⟨fun _ => 0,fun _ => 0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem Select.change (a : Select n k R) (u : ∀ i j, i < j → j < n → R i j → S i j) :
    Select n k S := by
  obtain ⟨f,g,p,t⟩ := a
  exact ⟨f,g,fun i => ⟨(p i).1,(p i).2.1,u _ _ (p i).1 (p i).2.1 (p i).2.2⟩,t⟩

theorem Select.lift (a : Select n k R) (p : Rising n f) (q : ∀ i < n, f i < m)
    (u : ∀ i j, i < j → j < n → R i j → S (f i) (f j)) :
    Select m k S := by
  obtain ⟨x,y,c,t⟩ := a
  refine ⟨fun i => f (x i),fun i => f (y i),fun i => ?_,fun i j l => ?_⟩
  · obtain ⟨v,e,r⟩ := c i
    exact ⟨p _ _ v e,q _ e,u _ _ v e r⟩
  exact p _ _ (t i j l) ((c j).1.trans (c j).2.1)

end
end Voronoi.TwinPaths
