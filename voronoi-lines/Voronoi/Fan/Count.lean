import Voronoi.Fan.Failures
import Voronoi.Fan.Closest
import Voronoi.Fan.Pack

/-!
# Paying for all endpoints, including those blocked by repeated feet
-/

namespace Voronoi.Fan

open Finset Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

variable [Fintype α]

omit [Fintype α] in
theorem Capacity.blocked (cap : Capacity d) (k : α)
    (u : U ⊆ singles L T x) (h : ∀ i ∈ U, Closest L T x i k) : U.card ≤ d := by
  refine cap U (fun i => (L i).foot x - (L k).foot x) ?_ ?_
  · intro i m
    obtain ⟨mk,ne,_⟩ := h i m
    exact sub_ne_zero.mpr ((mem_filter.mp (u m)).2 k mk ne.symm)
  intro i mi j mj ne
  rw [sub_sub_sub_cancel_right]
  exact (h i mi).2.2 _ (singles_sub (u mj)) ne.symm

theorem Capacity.all (cap : Capacity d) (big : 64 ≤ mult L x)
    (small : ¬ LargeGroup L (winners L x) x) :
    mult L x ≤ (endpoints L x).card + (d+1)*loadAt L x := by
  let T := winners L x
  let S := singles L T x
  let C := endpoints L x
  let R := repeats L T x
  have n : 64 ≤ T.card := big
  have bound : (S \ C).card ≤ R.card * d := by
    refine pay_flat (P:=Closest L T x) ?_ ?_
    · intro i m
      obtain ⟨a,b⟩ := mem_sdiff.mp m
      obtain ⟨k,h⟩ := closest_exists (L:=L) (x:=x) (singles_sub a) (by omega)
      refine ⟨k,mem_sdiff.mpr ⟨h.1,fun e => b ?_⟩,h⟩
      exact mem_filter.mpr ⟨mem_univ _,big,small,k,
        h.exposed (exact_winners _ _).tied a e (by omega)⟩
    intro k _
    exact cap.blocked k (fun _ m => (mem_sdiff.mp (mem_filter.mp m).1).1)
      (fun _ m => (mem_filter.mp m).2)
  have f : R.card + S.card = T.card := repeat_single L T x
  have s := le_card_sdiff C S
  change T.card ≤ C.card + (d+1)*R.card
  rw [add_mul,one_mul,mul_comm d]
  omega

/-- Only the points with a large continuing group, few repeated labels,
and large total multiplicity still need to be counted. -/
def Core (L : α → Site R3) (x : R3) :=
  Bad L x ∧ 1024 ≤ mult L x ∧ 256*loadAt L x < mult L x ∧
    LargeGroup L (winners L x) x

theorem Capacity.local_bound (cap : Capacity d) (p : Bad L x) (h : ¬ Core L x) :
    mult L x ≤ 1024 + (endpoints L x).card +
      (d+256)*(if Mark L x then loadAt L x else 0) := by
  by_cases m : 1024 ≤ mult L x
  · have eq : (if Mark L x then loadAt L x else 0) = loadAt L x := by
      split_ifs with b
      · rfl
      have ne : ¬ Common L (winners L x) x := by
        intro u
        have n := p.1.three
        have g := repeat_single L (winners L x) x
        rw [u.repeated (by omega)] at g
        have a := p.1.1
        omega
      exact (Nat.eq_zero_of_not_pos fun q => b (Or.inr ⟨ne,card_pos.mp q⟩)).symm
    rw [eq,add_mul]
    by_cases small : 256*loadAt L x < mult L x
    · have l := cap.all (L:=L) (x:=x) (by omega) (fun u => h ⟨p,m,small,u⟩)
      rw [add_mul,one_mul] at l
      omega
    · omega
  · omega

end
end Voronoi.Fan
