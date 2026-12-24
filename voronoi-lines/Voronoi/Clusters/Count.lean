import Voronoi.Exposure.Standard
import Voronoi.Clusters.Selected
import Voronoi.Chords.Count

/-!
# The count with a choice between ordinary length and transverse width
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

def Eligible (K : ℝ) (S : Sample R3 χ) := ∀ i ∈ S.M, Large S K i ∧ Shape S K i

theorem count (pk : 1 ≤ K) : Guard.Bound (χ:=χ) (Eligible K) := by
  obtain ⟨V⟩ := Exposure.motions χ
  obtain ⟨P⟩ := Exposure.orientations χ
  have k := one_pos.trans_le pk
  obtain ⟨η,p,b,t⟩ := patches V P (by linarith only [pk] : 1 ≤ 2*K)
  refine (Chords.all_chords V P (by positivity : 0 < η/K)).split (selected t) ?_
  intro S h
  let g (i : Finset S.label) := ∀ x ∈ i, ∀ y ∈ i, x ≠ y →
    (η/K)*S.d i ≤ ShortPairs.length S i x y
  let f (i) := decide (g i)
  refine ⟨f,?_⟩
  intro i _
  have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  by_cases e : f i = true
  · left
    intro j x y m
    have d : g j := of_decide_eq_true ((mem_fiber.mp m.mem).2.trans e)
    exact (d x m.left y m.right m.ne).trans_eq (length_dist S j x y)
  right
  intro j m
  have z : ¬g j := fun r => e ((mem_fiber.mp m).2.symm.trans (decide_eq_true r))
  unfold g at z
  push Not at z
  obtain ⟨u,l,v,r,d,s⟩ := z
  obtain ⟨x,y,c⟩ := minimum (sub m)
  obtain ⟨w,n,a⟩ := c.omit pk (h _ (sub m)).2
  have tiny : K*ShortPairs.length S j x y ≤ η*S.d j := by
    have l' := (c.least ⟨sub m,l,r,d⟩).trans s.le
    rw [div_mul_eq_mul_div] at l'
    rw [mul_comm]
    exact (le_div_iff₀ k).mp l'
  have cut : Cut S K η j x y w := ⟨c,n,tiny,b,pk,a⟩
  exact ⟨(h _ (sub m)).1,x,y,w,cut.sub sub m⟩

end
end Voronoi.Clusters
