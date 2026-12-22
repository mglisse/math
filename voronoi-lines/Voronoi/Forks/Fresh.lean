import Voronoi.Forks.Range
import Voronoi.Returns.Travel

/-!
# A cut at a descendant can avoid every ancestor together
-/

namespace Voronoi.Forks

open Finset Exponent Exponent.Count Nearest ContactOrder Paths
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k : Finset S.label} {x y : S.label}
variable {a t : Finset S.label → ℝ} {K : ℝ}

theorem lower (p : Measurements S a t) (mi : i ∈ S.M) : S.d i ≤ t i := by
  obtain ⟨z,mz,w,mw,h⟩ := (p.band _ mi).1
  rw [one_mul] at h
  have d := Height.h_bound (S.L z).unit (S.Q i w-S.Q i z)
  have b := d.trans (Aspect.span mi mz mw)
  rw [show S.Q i z = (S.L z).foot (S.X i) from rfl,Bundle.residual] at b
  have u := h.trans b
  apply le_of_mul_le_mul_left _ (p.pa _ mi)
  rw [mul_comm (a i) (t i),← p.size _ mi]
  exact u

theorem children (p : Measurements S a t) (mi : i ∈ S.M) (mj : j ∈ S.M)
    (mk : k ∈ S.M) (f : Local.Fork K S.Q S.d t i j k) (v : 4096 ≤ K) :
    Below S.Q S.d t i j ∧ Below S.Q S.d t i k := by
  have ne (l) (m : l ∈ S.M) : l.Nonempty := by
    obtain ⟨x,h,_⟩ := (S.s.mark _ m).attained
    exact ⟨x,h⟩
  have x := mul_le_mul_of_nonneg_right v (S.positive_d _ mi).le
  have r := mul_le_mul_of_nonneg_right v (p.pt _ mj).le
  have z := mul_le_mul_of_nonneg_right v (p.pt _ mk).le
  refine ⟨below f.ij (S.positive_d _ mi) (p.pt _ mj) (ne _ mj) (x.trans f.left.le) ?_,
    below f.ik (S.positive_d _ mi) (p.pt _ mk) (ne _ mk)
      (x.trans (f.left.trans f.later).le) (z.trans f.right.le)⟩
  linarith only [r,z,f.middle,f.right,lower p mk,p.pt _ mk]

/-- At every mark, all edges of one nonempty cut are new relative to
the entire collection of possible ancestors, across all trees. -/
theorem fresh (p : Measurements S a t) (mj : j ∈ S.M) :
    ∃ B : Finset S.label, B ⊆ j ∧ B.Nonempty ∧ (j \ B).Nonempty ∧
      ∀ x ∈ B, ∀ y ∈ j \ B, ∀ i ∈ S.M, Below S.Q S.d t i j → x ∈ i → y ∉ i := by
  obtain ⟨z,B,v⟩ := Returns.cut p mj
  refine ⟨B,v.sub,⟨z,v.mem⟩,v.high,?_⟩
  intro x l y r i mi u a₁ a₂
  have d : S.d i ≤ S.d j := by linarith only [u.di,u.grows]
  have h := u.apart (a i) (a j) (p.size _ mi) (p.size _ mj)
  have f := v.far p mi mj a₁ a₂ l r (Or.inl rfl) d (by norm_num : (1:ℝ) ≤ 2048)
    (by linarith only [h,p.pa _ mi])
  linarith only [f,u.near _ a₁ _ (v.sub l),u.di]

end
end Voronoi.Forks
