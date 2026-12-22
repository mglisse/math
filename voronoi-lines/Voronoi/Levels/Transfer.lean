import Voronoi.Levels.SpecialCount
import Voronoi.Levels.OrdinaryCount

/-!
# Preserving a quadratic generic allowance for the feature count
-/

namespace Voronoi.Levels

open Exponent Exponent.Nearest Arbitrary Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v o : R3} {t r s : ℝ} {a b d m n G : ℕ}

theorem combined_allowance : ∃ d : ℕ, 0 < d ∧ FewMin d ∧
    ∀ {α : Type} {L : α → Site R3} {G : ℕ}, 1 ≤ G → NearCost L G → Allowance L d G := by
  obtain ⟨a,p,f⟩ := fixed_allowance
  obtain ⟨k,_,u⟩ := few_min
  refine ⟨a+k,by omega,?_,?_⟩
  · intro α ne L T n o A h
    exact (u L T n o A h).trans (Nat.le_add_left _ _)
  · intro α L G q g
    have e := f q g
    have l := Nat.le_add_right a k
    exact ⟨e.base.trans l,e.colors.trans l,e.tags.mono l,e.sphere.trans l,q,g⟩

theorem distinct_bound [Fintype α] [Nonempty α]
    (c : Allowance L d G) (lines : Distinct L) (few : FewMin d) :
    Fintype.card (Cell L) ≤ d^13 * (G * (Fintype.card α)^2) := by
  obtain ⟨P,e,_⟩ := listed c lines
  obtain ⟨o,w⟩ := ready L P
  obtain ⟨b⟩ := sections w lines
  let M := G * (Fintype.card α)^2
  have p : P.card ≤ d^2 * M :=
    listed_count c lines (fun x m => show x ∈ {y | Listed L y} by rw [← e]; exact m)
  have f : (Fintype.card α)^2 ≤ M := Nat.le_mul_of_pos_left _ c.one
  have g : (Finset.univ : Finset (Cell L)).card ≤
      M + (d^12*M + (d*M + (d^12*M + (d^2*M + (d^2*M + d^11*M))))) := by
    refine split_count (fun C _ => classify o e C)
      (fun _ _ h => (Cell.singletons lines h).trans f) ?_
    intro A _ h
    refine split_count h (fun _ _ => via_cheap c lines) ?_
    intro B _ k
    refine split_count k (fun _ _ m => (pair_count few o m).trans (Nat.mul_le_mul_left d f)) ?_
    intro D _ r
    refine split_count r (fun _ _ => ordinary_count c lines few) ?_
    intro E _ s
    exact split_count s (fun _ _ a => (at_listed a).trans p) (fun _ _ a =>
      (b.starts c lines a).trans (Nat.add_le_add_right p _))
  rw [card_univ] at g
  have a : 1 + (d^12 + (d + (d^12 + (d^2 + (d^2 + d^11))))) ≤ d^13 := by
    have l : d ≤ d^12 := by simpa using Nat.pow_le_pow_right c.pos (by decide : 1 ≤ 12)
    have m := Nat.pow_le_pow_right c.pos (by decide : 2 ≤ 12)
    have r := Nat.pow_le_pow_right c.pos (by decide : 11 ≤ 12)
    nlinarith only [c.base,l,m,r,Nat.mul_le_mul_right (d^12) c.base]
  exact g.trans ((le_of_eq (by ring :
    _ = (1 + (d^12 + (d + (d^12 + (d^2 + (d^2 + d^11))))))*M)).trans
      (Nat.mul_le_mul_right _ a))

/-- The implied constant is absolute. The generic assumption is needed
only for the diagrams of sizes up to the number of input labels. -/
theorem transfer : ∃ K : ℕ, 0 < K ∧
    ∀ {α : Type} [Fintype α], 1 ≤ Fintype.card α →
    ∀ G : ℕ, 1 ≤ G → GenericCost (Fintype.card α) G →
    ∀ L : α → Site R3, (features L).Finite ∧
      (features L).ncard ≤ K * (G * (Fintype.card α)^2) := by
  obtain ⟨d,pos,few,use⟩ := combined_allowance
  refine ⟨d^13,by positivity,?_⟩
  intro α _ h G one generic L
  haveI : Nonempty α := Fintype.card_pos_iff.mp h
  obtain ⟨ι,f,p,u,B,dist,size⟩ := collapse L
  haveI : Nonempty ι := Fintype.card_pos_iff.mp p
  have g : GenericCost (Fintype.card ι) G := fun n m => generic n (m.trans u)
  have z := size.trans (distinct_bound (use one (g.near B)) dist few)
  refine ⟨finite_features L,?_⟩
  rw [card_features]
  exact z.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u _)))

end Voronoi.Levels
