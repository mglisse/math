import Voronoi.Screen.Last

/-!
# One step costs at most twelve lists of pivot comparisons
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

def per (t k : ℕ) := 6*(2*(t*k))

theorem grow (p : Basis V E W D P k h M) (d : Width V F t)
    (b : n ≤ h) (s : F ⊆ E) (q : G ⊆ F) (z : Reserved V F G P l u)
    (a : Budget F H m) (x : Ready V E F W D P H n) :
    ∃ K, Budget G K (m+per t k) ∧ Ready V E G W D P K (n+1) := by
  obtain ⟨lo,hi,r⟩ := x _ le_rfl
  obtain ⟨R,e,e'⟩ := endpoints p b s d r.lower
  obtain ⟨B,f,f'⟩ := endpoints p b s d r.upper
  exact ⟨_,budget a e f q z,advance x s q z r e' f'⟩

end
end Voronoi.Screen
