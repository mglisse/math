import Voronoi.Span.Caps

/-!
# One common scale between the diameters and the pressure scales
-/

namespace Voronoi.Span

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {N O Z X Y U : R3} {c δ ε η J L R K T D : ℝ}
variable {b n m q k h : ℕ} {P : Angles χ} {f g x y : ℕ → ℕ} {V : ℕ → Motion χ}
open Tier
attribute [local instance] Exposure.geometry
open Breadth Travel Transverse ContactOrder

theorem between_count (pk : 1 ≤ K) : Guard.Bound (χ:=χ) (between K).applies (Rate μ 2) := by
  obtain ⟨V,pv⟩ := Current.motion_for μ χ
  obtain ⟨P,pz⟩ := Current.angles_for μ χ
  let p := P.atQ 0
  let c := min 1 p.δ / 1000
  have v := p.pos
  have pc : 0 < c := by unfold c; positivity
  have small : 1000*c ≤ min 1 p.δ := by unfold c; linarith
  obtain ⟨low,high⟩ := le_min_iff.mp small
  obtain ⟨ε,η,J,g⟩ := Setup.make pc low
  let L := max (1000000*Width.cut p) (64/c)
  have cut : 1000000*Width.cut p ≤ L := le_max_left _ _
  have fee : 64 ≤ L*c := (div_le_iff₀ pc).mp (le_max_right _ _)
  have pl : 0 < L := by linarith only [cut,Width.pos_cut p]
  have kp : 0 < K := by linarith only [pk]
  refine (Span.limited pv pz g (show 100*c ≤ p.δ by linarith only [high,pc])).split
    (Span.wide_count pv pz (mul_pos kp pl)) ?_
  rintro S ⟨d,h,q,T,pt,b⟩
  obtain ⟨a,z,e⟩ := Paths.measurements q
  let D := T/L
  have pd : 0 < D := div_pos pt pl
  have eq : L*D = T := mul_div_cancel₀ _ pl.ne'
  let k := fun i => decide (S.d i ≤ D)
  refine ⟨k,?_⟩
  intro i _
  have sub : (S.piece k i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  by_cases u : k i = true
  · left
    have short (j) (m : j ∈ (S.piece k i).M) : S.d j ≤ D :=
      of_decide_eq_true ((mem_fiber.mp m).2.trans u)
    have time (j) (m : j ∈ S.M) : T ≤ d j^2/h j :=
      (le_div_iff₀ (e _ m).2).mpr (b _ m).2
    refine ⟨T,D,a,_,z.sub sub,pd,(mul_le_mul_of_nonneg_right cut pd.le).trans_eq eq,short,
      ?_,fun _ m => time _ (sub m)⟩
    intro j m
    have r := (mul_le_mul_of_nonneg_right (time _ (sub m)) (z.pa _ (sub m)).le).trans_eq
      (z.size _ (sub m)).symm
    apply le_of_mul_le_mul_left _ pt
    linarith only [r,mul_le_mul_of_nonneg_right fee pd.le,mul_le_mul_of_nonneg_right
      (short _ m) (by norm_num : (0:ℝ) ≤ 64),congrArg (·*c) eq]
  right
  refine ⟨D,?_⟩
  intro j m
  have r : ¬S.d j ≤ D := fun h => u ((mem_fiber.mp m).2.symm.trans (decide_eq_true h))
  change D ≤ S.d j ∧ S.d j ≤ K*L*D
  rw [mul_assoc,eq,← (q _ (sub m)).1]
  exact ⟨(lt_of_not_ge r).le.trans_eq (q _ (sub m)).1.symm,(b _ (sub m)).1⟩

end
end Voronoi.Span
