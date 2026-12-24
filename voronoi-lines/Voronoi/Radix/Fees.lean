import Voronoi.Origins.Path
import Voronoi.Radix.Group

/-!
# Grouping before using the angular count
-/

namespace Voronoi.Radix

open Origins

open Revisits Fine Depot Finset Timeline Tickets Branches Lanes
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q r s : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {w w' : γ → τ} {a : Trio ι α}
variable {b n D K L h m F N : ℕ}
variable {R : ι → ι → Prop} {G : ι → Prop} {d t : ι → γ}
variable {g : ι → ν} {u : ι → δ}
open Repetition Heavy
variable [PartialOrder γ]
open Exponent.Nearest
variable {X : Type} [PseudoMetricSpace X]
variable {x : ι → X} {o : X} {S : ℝ} {Y W A B T : ι → ℝ}
variable {c : γ → X} {len : γ → ℝ}
variable {o₀ : γ}

variable (l : Layout I p t len c x Y A B)
include l

theorem region_count (sub : J ⊆ I) (w : Travel J a Y T N)
    (u : Angular J a (fun i => (r i,s i,k i)) p x A B T m)
    (v : ∀ i ∈ I, t i ≤ r i ∧ r i ≤ p i ∧ p i ≤ s i)
    (z : Region I J p r o₀) :
    J.card ≤ price J a (fun i => (r i,s i,k i)) p * (m + 2*(N+m)) := by
  have lay := l.sub sub
  rcases z with path|edge
  · rw [mul_add]
    apply Fine.split (fun i => dist (x i) (c o₀) ≤ 100*len (p i))
    · intro J j b
      exact (u _ j ⟨c o₀,.inl (fun _ q => (b _ q).trans (lay.pin _ (j q)))⟩).trans
        (Nat.mul_le_mul_right _ (price_sub j ..))
    intro J j b
    exact (far_count (lay.sub j) (fun _ y => w _ (y.trans j)) (u.sub j)
      (fun _ t => v _ (sub (j t))) (fun _ t => path _ (j t)) (fun _ t => lt_of_not_ge (b _ t))).trans
        (Nat.mul_le_mul_right _ (price_sub j ..))
  refine (range (S:=len o₀) (o:=c o₀) w u ?_).trans (Nat.mul_le_mul_left _ (by omega))
  intro i y
  obtain ⟨a,⟨j,n,e,p⟩,_⟩ := edge i y
  have b := (lay.coarse i y).trans (l.antitone a)
  exact ⟨lay.placed i y _ a,b,by
    linarith only [b,lay.pos i y,l.antitone ((v j n).1.trans p),l.room (sub y) n e.symm]⟩

end
end Voronoi.Radix
