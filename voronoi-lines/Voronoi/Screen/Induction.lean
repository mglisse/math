import Voronoi.Screen.Step

/-!
# All lengths at additive cost in both density and exceptions
-/

namespace Voronoi.Screen

open Finset Fast Homogeneous Cohesion Pivots
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}
variable {lo hi : Bool → α → α}
variable {H K R B : α → Finset ι} {l u : Bool → α → α} {t v w : ℕ}

/-- For stars of size at most 2^t, n rounds remove at most n edges per
vertex and exclude at most 12ntk layers for each remaining edge. -/
theorem iterated (p : Basis V E W D P k h M) (l : Width V E t)
    (b : n ≤ h+1) (big : (d+n)*vertices V E < E.card) :
    ∃ F ⊆ E, d*vertices V F < F.card ∧
      ∃ H, Budget F H (n*per t k) ∧ Ready V E F W D P H n := by
  induction n generalizing d with
  | zero =>
    exact ⟨_,Subset.rfl,big,_,fun _ _ => by simp,start V E W D P⟩
  | succ n ih =>
    rw [show d+(n+1) = d+1+n by omega] at big
    obtain ⟨F,u,g,H,c,y⟩ := ih (by omega) big
    obtain ⟨G,q,a,K,z,r⟩ := step p l (by omega) u y c g
    rw [Nat.succ_mul]
    exact ⟨_,q.trans u,a,K,z,r⟩

end
end Voronoi.Screen
