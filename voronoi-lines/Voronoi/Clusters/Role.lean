import Voronoi.Clusters.Cut

/-!
# Keeping the isolated contact in a fixed role
-/

namespace Voronoi.Clusters

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
open ShortPairs TwoScales
variable {D₀ : S.label → Prop} {w : Finset S.label → ℝ} {Y₀ : Finset S.label → R3}

def Away (S : Sample R3 χ) (z : S.label) (u : S.label) := S.color u ≠ S.color z

namespace Cut

variable (b : Cut S K η i x y z)
include b

theorem away (h : u ∈ i) : Away S z u ↔ u ≠ z :=
  ⟨fun d e => d (congrArg S.color e),fun d e => d (S.s.inj i b.hit.mem h b.mem e)⟩

theorem keep (h : u ∈ i) (f : Away S z u) : u ∈ i.erase z :=
  mem_erase.mpr ⟨(b.away h).mp f,h⟩

theorem one (e : S.Hit i u v) : Away S z u ∨ Away S z v := by
  rw [b.away e.left,b.away e.right]
  exact or_iff_not_imp_left.mpr fun r h => e.ne ((not_not.mp r).trans h.symm)

theorem sep (e : S.Hit i u v) (d : ¬ (Away S z u ∧ Away S z v)) :
    S.d i ≤ 2*ShortPairs.length S i u v := by
  rw [b.away e.left,b.away e.right] at d
  by_cases k : v = z
  · rw [k]
    exact b.far e.left (e.ne.trans_eq k)
  have f : u = z := by_contra fun l => d ⟨l,k⟩
  rw [length_comm,f]
  exact b.far e.right k

theorem mate (u : S.label) : ∃ v ∈ i, u ≠ v ∧ Away S z v := by
  by_cases k : u = x
  · exact ⟨y,b.hit.right,k.trans_ne b.hit.ne,(b.away b.hit.right).mpr (mem_erase.mp b.ends.2).1⟩
  exact ⟨x,b.hit.left,k,(b.away b.hit.left).mpr (mem_erase.mp b.ends.1).1⟩

theorem anchor : Anchor S (Away S z) (2*K) i (S.Q i x) (ShortPairs.length S i x y) := by
  have up := le_mul_of_one_le_left (length_pos b.hit).le b.big
  refine ⟨length_pos b.hit,(mul_le_mul_of_nonneg_left up
    (by positivity : 0 ≤ 1000000000*(2*K)^2)).trans b.upper,
    fun u h => (S.s.mark _ b.hit.mem).spread _ h _ b.hit.left,?_⟩
  intro u v e l r
  have f := b.keep e.left l
  have g := b.keep e.right r
  exact ⟨b.least e,by linarith only [b.rest _ f _ g,up,length_pos b.hit],b.close e f g⟩

theorem width (p : Measurements S a t) (w : a i*S.d i = Visits.width S i i)
    (h : Large S K i) (e : S.Hit i u v) (m : Away S z u) (n : Away S z v) :
    a i*S.d i ≤ 2*K*‖side S i u v‖ := by
  refine both p e w h b.big ?_
  have l := b.rest _ (b.keep e.left m) _ (b.keep e.right n)
  have r : 12*K ≤ 1000000000*(2*K)^2 := by nlinarith only [b.big]
  exact (mul_le_mul_of_nonneg_right r (length_pos e).le).trans
    ((mul_le_mul_of_nonneg_left l (by positivity)).trans b.upper)

end Cut

end
end Voronoi.Clusters
