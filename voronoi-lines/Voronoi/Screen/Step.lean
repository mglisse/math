import Voronoi.Screen.Extend

/-!
# Pruning the last edge at every vertex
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

theorem step (p : Basis V E W D P k h M) (l : Width V E t)
    (b : n ≤ h) (s : F ⊆ E) (x : Ready V E F W D P H n) (y : Budget F H m)
    (big : (d+1)*vertices V F < F.card) :
    ∃ G ⊆ F, d*vertices V G < G.card ∧
      ∃ K, Budget G K (m+per t k) ∧ Ready V E G W D P K (n+1) := by
  obtain ⟨G,q,u,w⟩ := Terminals.prune V p.agree.total big
  obtain ⟨f,g,a⟩ := Terminals.choices (p.agree.strict.sub s) p.agree.total w
  exact ⟨_,q,u,grow p (l.sub s) b s q a y x⟩

end
end Voronoi.Screen
