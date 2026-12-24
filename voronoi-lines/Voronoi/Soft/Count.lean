import Voronoi.Exposure.Standard
import Voronoi.Soft.Selected

/-!
# Counting exact triples and quartets under the alternative local comparisons
-/

namespace Voronoi.Soft

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
open ShortPairs
variable {w : Finset S.label → ℝ}
variable {D₀ : S.label → Prop}

def Eligible (K : ℝ) (S : Sample R3 χ) := ∀ i ∈ S.M, Large S K i ∧ Clusters.Shape S K i

theorem count_at (j₀ : ℕ) (pk : 1 ≤ K) : Guard.Bound (χ:=χ) (Eligible K) (Agreement.Bound j₀) := by
  obtain ⟨V,pv⟩ := Interleave.motion χ j₀
  obtain ⟨P,pz⟩ := Interleave.angles χ
  have k := one_pos.trans_le pk
  obtain ⟨B,h,v⟩ := patches V P pv (pz _)
  let A := 64000000*scale B*K
  have t₀ : Threshold K A B := by
    refine ⟨pk,?_,h,le_rfl⟩
    unfold A scale
    linarith only [mul_pos h k,k]
  obtain ⟨η,p,b,t⟩ := v (2*A) (by linarith only [t₀.pk])
  refine (Chords.all_chords_at V P (pv _) (pz _) (by positivity : 0 < η/K)).split (selected t₀ b t) ?_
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
    exact (d x m.left y m.right m.ne).trans_eq (Clusters.length_dist S j x y)
  right
  intro j m
  have z : ¬g j := fun r => e ((mem_fiber.mp m).2.symm.trans (decide_eq_true r))
  unfold g at z
  push Not at z
  obtain ⟨u,l,v,r,d,s⟩ := z
  obtain ⟨x,y,c⟩ := Clusters.minimum (sub m)
  obtain ⟨w,n,a⟩ := c.omit pk (h _ (sub m)).2
  have tiny : K*ShortPairs.length S j x y ≤ η*S.d j := by
    have l' := (c.least ⟨sub m,l,r,d⟩).trans s.le
    rw [div_mul_eq_mul_div] at l'
    rw [mul_comm]
    exact (le_div_iff₀ k).mp l'
  have cut : Clusters.Cut S K η j x y w := ⟨c,n,tiny,by
    unfold factor at b
    linarith only [b,mul_pos (sq_pos_of_pos k) p,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ k.le t₀.high 2) p.le],pk,a⟩
  exact ⟨(h _ (sub m)).1,x,y,w,cut.sub sub m⟩

theorem count (pk : 1 ≤ K) : Guard.Bound (χ:=χ) (Eligible K) := 
  (count_at 1 pk).classical_rate

end
end Voronoi.Soft
