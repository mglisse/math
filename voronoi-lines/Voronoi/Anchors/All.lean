import Voronoi.Anchors.Middle
import Voronoi.Anchors.Near

/-!
# A single logarithm for arbitrary positions and directions
-/

namespace Voronoi.Anchors

open Finset Exponent Exponent.Count Nearest Budget Orders Short Polar
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {k m b n D r q l : ℕ} {K R H c C δ M ε s η : ℝ} {N : R3}
variable {L B α θ κ : ℝ} {M' O : R3} {a : Finset S.label → ℝ}

theorem around
    (small : Pass (χ:=χ) (fun N S => Scene δ ε H N S ∧ CloseAxis S N c))
    (big : Pass (χ:=χ) (fun N S => Scene δ ε H N S ∧ Away S N c)) :
    Pass (χ:=χ) (Scene δ ε H) := by
  refine small.divide big ?_
  intro N S d
  let f (i) := decide (‖S.W N i‖ ≤ c*S.d i)
  refine ⟨f,?_⟩
  intro i _
  have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have eq (j) (hj : j ∈ (S.piece f i).M) : f j = f i := (mem_fiber.mp hj).2
  by_cases z : f i = true
  · exact .inl ⟨d.sub sub,fun _ hj => of_decide_eq_true ((eq _ hj).trans z)⟩
  · refine .inr ⟨d.sub sub,?_⟩
    intro j hj
    exact (lt_of_not_ge (fun e => z ((eq _ hj).symm.trans (decide_eq_true e)))).le

/-- All constants can be fixed before the input and the graph parameter q. -/
theorem all_samples [Geometry χ] (V : Motion χ) (P : Angles χ) :
    Feasible (χ:=χ) 1 (fun _ _ => True) := by
  obtain ⟨H₀,endpoints⟩ := Short.orders V P (C:=201) le_rfl
  obtain ⟨α,θ,pa,cut,pt,ct,t⟩ := horizontal_stage V P
  let δ := (P.atQ 0).δ
  have pd : 0 < δ := (P.atQ 0).pos
  have sd : δ ≤ 1 := (P.atQ 0).small
  let C := 201+(2*(2/δ)+2)
  have cost : 2*(2/δ)+2 ≤ C := by unfold C; linarith
  have big : 201 ≤ C := by unfold C; exact le_add_of_nonneg_right (by positivity)
  let c := α/1000000
  have pc : 0 < c := by unfold c; positivity
  have low : c ≤ 1/10000 := by unfold c; linarith only [cut]
  let ε := δ^2*c/100
  have pe : 0 < ε := by unfold ε; positivity
  let K := 16/(ε*c)
  have p : Margin δ c ε ε K :=
    ⟨pd,sd,pc,by linarith only [low],le_rfl,by unfold ε; ring,
      mul_div_cancel₀ _ (mul_pos pe pc).ne'⟩
  have tiny : ε ≤ c := by linarith only [p.bound,mul_le_of_le_one_left pc.le sd,pc]
  have pay : 100*20100*ε ≤ 1 := by unfold c at tiny; linarith only [tiny,cut]
  let H := max (max H₀ (8*C)) (max (2*C/δ) (4/θ))
  have a : H₀ ≤ H := (le_max_left _ _).trans (le_max_left _ _)
  have b : 8*C ≤ H := (le_max_right _ _).trans (le_max_left _ _)
  have cap : 2*C ≤ δ*H := (div_le_iff₀' pd).mp ((le_max_left _ _).trans (le_max_right _ _))
  have ch : 4 ≤ θ*H := (div_le_iff₀' pt).mp ((le_max_right _ _).trans (le_max_right _ _))
  have large : 4 ≤ H := by linarith only [b,big]
  have mid := middle V P big b cap (by linarith only [low] : c ≤ 1/100) cost p
  have near := central V P t pa cut ct pc low (by unfold c; linarith only [pa]) tiny pay
    (by linarith only [b,big] : 2*201 ≤ H) ch (by change 2*201 ≤ δ*H; linarith only [big,cap])
  exact reduce V P pe p.size (by linarith only [large] : 1 ≤ H)
    (bearing pd sd p.size large (around near mid) (endpoints H a))

end
end Voronoi.Anchors
