import Voronoi.FixedOrder.Count

/-!
# A single layer on at least half the edges
-/

namespace Voronoi.FixedOrder

open Finset Fast Homogeneous Cohesion Pivots Screen
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}
variable {lo hi : Bool → α → α}
variable {H K R B : α → Finset ι} {l u : Bool → α → α} {t v w : ℕ}

theorem select (p : Basis V E W D P k h M)
    (u : Ready V E F W D P H (h+1)) (z : Budget F H ((h+1)*per t k))
    (many : 2*allowance h k t < W.card) (big : 2*d*vertices V F < F.card) :
    ∃ i ∈ W, ∃ G ⊆ F, d*vertices V G < G.card ∧ Proper V G (D i) h M := by
  rw [mul_assoc] at big
  obtain ⟨i,w,a⟩ := average big many (fun _ m => failures p u m z)
  let G := F.filter fun x => works V F H D P h M x i
  have q : G ⊆ active F H i := by
    intro x h
    obtain ⟨m,e⟩ := mem_filter.mp h
    exact member.mpr ⟨m,e.1⟩
  have r : G ⊆ F := filter_subset ..
  exact ⟨i,w,G,r,(Nat.mul_le_mul_left d (vertices_mono V r)).trans_lt a,
    Extremes.pass q p.agree.total (fun _ m => (mem_filter.mp m).2.2)⟩

end
end Voronoi.FixedOrder
