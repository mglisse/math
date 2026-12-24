import Voronoi.Extremes.Request

/-!
# A layer working for every walk with a prescribed starting edge
-/

namespace Voronoi.Extremes

open Finset Fast Homogeneous Cohesion Terminals
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}
variable {lo hi : Bool → α → α} {Y : Bool → α → Finset α} {L : Bool → Finset ι}
variable {δ : Type} {Z : Bool → α → δ}

theorem all_lengths (p : Basis V E W D P k h M)
    (u : Ready V E U F W D P (h+1)) (l : e ∈ F) (s : (h+1)*(2*k) < W.card) :
    ∃ i ∈ W, good U F P M e (h+1) (D i) := by
  let T := range (h+1) ×ˢ (univ : Finset Bool)
  let bad (a : ℕ × Bool) := W.filter (fun i => ¬Request U F P M e a.2 a.1 (D i))
  have card : (T.biUnion bad).card ≤ (h+1)*(2*k) := by
    refine card_biUnion_le.trans ((sum_le_sum (g:=fun _ => k) ?_).trans ?_)
    · intro a t
      exact one p u l (Nat.le_of_lt_succ (mem_range.mp (mem_product.mp t).1)) a.2
    · simp [T, Nat.mul_assoc]
  have outside : ¬W ⊆ T.biUnion bad := fun q => (card_le_card q).not_gt (card.trans_lt s)
  obtain ⟨i,m,z⟩ := not_subset.mp outside
  refine ⟨i,m,?_⟩
  intro n g a
  by_contra x
  exact z (mem_biUnion.mpr ⟨(n,a),mem_product.mpr ⟨mem_range.mpr g,mem_univ _⟩,
    mem_filter.mpr ⟨m,x⟩⟩)

/-- Partitioning by the successful layer costs at most the initial number
of layers. The two sides of an edge use the same layer. -/
theorem subset (p : Basis V E W D P k h M) (u : Ready V E U F W D P (h+1))
    (s : (h+1)*(2*k) < W.card) (z : b*d*vertices U F < F.card)
    (w : W.card ≤ b) :
    ∃ i ∈ W, ∃ G ⊆ F, d*vertices U G < G.card ∧
      ∀ e ∈ G, good U F P M e (h+1) (D i) := by
  let g (i : ι) := F.filter fun e => good U F P M e (h+1) (D i)
  by_cases large : ∃ i ∈ W, d*vertices U F < (g i).card
  · obtain ⟨i,m,a⟩ := large
    exact ⟨i,m,g i,filter_subset ..,(Nat.mul_le_mul_left d
      (vertices_mono U (filter_subset ..))).trans_lt a,fun _ l => (mem_filter.mp l).2⟩
  have t : F ⊆ W.biUnion g := by
    intro e l
    obtain ⟨i,m,q⟩ := all_lengths p u l s
    exact mem_biUnion.mpr ⟨i,m,mem_filter.mpr ⟨l,q⟩⟩
  have cap i (m : i ∈ W) : (g i).card ≤ d*vertices U F :=
    le_of_not_gt fun a => large ⟨i,m,a⟩
  exfalso
  apply z.not_ge
  refine (card_le_card t).trans (card_biUnion_le.trans ((sum_le_sum cap).trans ?_))
  rw [sum_const,smul_eq_mul,Nat.mul_assoc b]
  exact Nat.mul_le_mul_right _ w

end
end Voronoi.Extremes
