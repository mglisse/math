import Voronoi.SeparatedRows.Data

/-!
# A uniform bound for samples with separated contacts
-/

namespace Voronoi.SeparatedRows

open Finset Exponent Exponent.Count Exponent.Nearest Tier Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {d : ℕ} {τ : ℝ}

theorem exposed (d : ℕ) (pt : 0 < τ) :
    Guard.Bound (χ:=some d) (fun S => Separated S τ) (Rate .height 1) := by
  let c := min 1 (τ/5)
  have pc : 0 < c := by unfold c; positivity
  have cmp : 5*c ≤ τ := by linarith only [show c ≤ τ/5 from min_le_right ..]
  obtain ⟨D₀⟩ := DiameterRows.build d
  obtain ⟨B,A,K,R,D,b⟩ := PinnedRadii.boost pc (show c ≤ 1 from min_le_left ..)
    (by norm_num : (1:ℝ) ≤ 1000000)
  have pe : 0 < c^2/10000 := by positivity
  obtain ⟨p⟩ := LongStars.setup d pc pe R
  obtain ⟨z,pz,s⟩ := LongStars.enough p b pe le_rfl
  apply ThinSamples.price D₀ pz (sub d τ) (face d τ) p.one b.pk
  intro ξ _ l
  apply LongStars.constant (s l)
  rintro S ⟨m,_,a,t,g⟩
  exact ⟨a,t,g,fun i x y v =>
    (mul_le_mul_of_nonneg_right cmp (S.positive_d _ v.mem).le).trans (m v)⟩

theorem samples (χ : Option ℕ) (p : 0 < τ) :
    Guard.Bound (χ:=χ) (fun S => Separated S τ) (Rate .height 1) := by
  cases χ with
  | none =>
    obtain ⟨f,v,c⟩ := exposed 0 p
    exact ⟨f,v,fun S h => c (ContactOrder.recorded S)
      (fun _ _ _ a => h ⟨a.mem,a.left,a.right,a.ne⟩)⟩
  | some d => exact exposed d p

end
end Voronoi.SeparatedRows
