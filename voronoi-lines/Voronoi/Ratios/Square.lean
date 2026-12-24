import Voronoi.Ratios.Rules

/-!
# An aspect ratio between A and twice its square
-/

namespace Voronoi.Ratios

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
open Tier (Cost Rate)
attribute [local instance] Exposure.geometry
open Transverse ContactOrder Breadth Paths
variable {ε : ℝ} {D : ℕ}

open Travel Precision

theorem square : Guard.Bound (χ:=χ) law.applies (Tier.Rate .height 2) := by
  refine rules _ ?_
  intro V P pv pz c ε η J p e l tiny
  have pc : 0 < Stations.factor J := mul_pos (by norm_num) p.jp
  let M := 2*Falling.threshold P
  have pm : 0 < M := mul_pos two_pos (Falling.threshold_pos _)
  obtain ⟨k,cost₀⟩ := plenty p.ph (Falling.amount P 2 (Stations.factor J*2*M))
  refine (Platforms.prepared pv pz p e l tiny).partition (shades k 1) ?_
  rintro S ⟨a,t,q,⟨d,w,m₀,A,pa,ok⟩,U,cap⟩
  let m := Nat.log 2 1+k+1
  let z := fun i => Dyadic.color m (S.d i)
  refine ⟨Fin (m+1),z,(card_le_univ _).trans (by simp [m,shades]),?_⟩
  intro x _
  let Y := S.piece z x
  have b : Y.M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have pn : 1 ≤ (1 : ℕ) := le_rfl
  have diam (i) (mi : i ∈ Y.M) (j) (mj : j ∈ Y.M)
      (u : Dyadic.idx (S.d i) < Dyadic.idx (S.d j)) :=
    Falling.split_for p pn (cost₀ _ pn) (S.positive_d _ (b mi)) (S.positive_d _ (b mj))
      (show z i = z j from (mem_fiber.mp mi).2.trans (mem_fiber.mp mj).2.symm) u
  refine ⟨a,t,q.sub b,⟨U,cap.unit,fun _ m => cap.near _ (b m)⟩,?_,?_⟩
  · intro i mi j mj h
    change 1000000*S.d i ≤ unitCost η 1*S.d j
    have d := S.positive_d _ (b mi)
    linarith only [d,(diam _ mi _ mj (Plateaus.bands d h)).2.1]
  have band (i) (mi : i ∈ Y.M) : A*S.d i ≤ t i ∧ t i ≤ 2*A^2*S.d i := by
    have v := ok _ (b mi)
    rw [(m₀ _ (b mi)).2.2,(m₀ _ (b mi)).1] at v
    exact v
  intro i mi u mu k mk j mj e₁ e₂ _ e₃
  exact jumps pa pc.le pm (budget p.ph pn).1.le (band _ mi).2 (diam _ mi _ mu e₁).2.2
    ((band _ mu).1.trans (e₂.trans (Falling.ends P (b mk)).2))
    ((band _ mk).1.trans (e₃.trans (Falling.ends P (b mj)).2))

end
end Voronoi.Ratios
