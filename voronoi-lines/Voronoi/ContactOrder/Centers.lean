import Voronoi.ContactOrder.Distances

/-!
# A fixed number of center groups per incident vertex
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r δ η : ℝ}
open Endpoint Timeline
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}
open Height
variable {B : Scale R3} {X Y N T : R3}

namespace Far
variable (u : Far P H L η)
include u

theorem difference (h : e ∈ H) (g : w ∈ H) (p : side a e = side a w)
    (l : d ≤ P.D e) (j : d ≤ P.D w) : |P.r0 e-P.r0 w| * d ≤ 14*P.A.core := by
  rcases le_total (P.r0 e) (P.r0 w) with f|f
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr f)]
    exact (mul_le_mul_of_nonneg_left l (sub_nonneg.mpr f)).trans (u.core_gap h g p)
  · rw [abs_of_nonneg (sub_nonneg.mpr f)]
    exact (mul_le_mul_of_nonneg_left j (sub_nonneg.mpr f)).trans (u.core_gap g h p.symm)

theorem advance (h : e ∈ H) (g : w ∈ H) (p : side a e = side a w) :
    ‖P.Y w-P.Y e-(P.r0 w-P.r0 e) • P.N e a‖ ≤ 3*P.A.core := by
  have t := u.same_site h g p _ (u.pos g).le (u.start g).2
  rw [u.center h a,u.center g a,sub_smul]
  rw [smul_sub] at t
  convert t using 2
  abel

end Far

namespace Narrow
variable (u : Narrow P H L η B)
include u

theorem close_centers (h : e ∈ H) (g : w ∈ H) (p : side a e = side a w) :
    B.D * ‖S.Y B (P.base w)-S.Y B (P.base e)‖ ≤ 40 * P.A.core := by
  have d := u.difference h g p (u.low _ h) (u.low _ g)
  have f := (chart_le B _).trans (u.advance h g p)
  rw [map_sub,map_sub,map_smul] at f
  have v := norm_sub_norm_le (B.chart (P.Y w)-B.chart (P.Y e))
    ((P.r0 w-P.r0 e) • B.chart (P.N e a))
  rw [norm_smul,Real.norm_eq_abs,abs_sub_comm] at v
  change B.D * ‖B.chart (P.Y w)-B.chart (P.Y e)‖ ≤ 40*P.A.core
  linarith only [f,d,mul_le_mul_of_nonneg_left v B.pos.le,P.A.core_pos,
    mul_le_mul_of_nonneg_left (u.view h a) (mul_nonneg B.pos.le (abs_nonneg (P.r0 e-P.r0 w)))]

theorem group (pack : Spatial.Packing R3 (1+1) n)
    (pay : ∀ F ⊆ H, F.Nonempty →
      (∀ e ∈ F, ∀ w ∈ F, ‖S.Y B (P.base w)-S.Y B (P.base e)‖ ≤ 40*P.A.core/B.D) →
      Cheap F C) : Cheap H (C*(2*(n*2))) := by
  have pc := P.A.core_pos
  have d := B.pos
  refine boxes (f:=fun e => S.Y B (P.base e)) (by positivity : 0 < 40*P.A.core/B.D) pack ?_ ?_
  · intro a e h w g z
    rw [one_mul,dist_eq_norm,le_div_iff₀ d,mul_comm]
    exact u.close_centers g h z.symm
  · intro F s h q
    refine pay F s h ?_
    intro e v w l
    rw [← dist_eq_norm]
    exact q w l e v

end Narrow

end
end Voronoi.ContactOrder
