import Voronoi.StationRules.Reduce
import Voronoi.Precision.Square

/-!
# One exponential across a whole square range
-/

namespace Voronoi.SquareBand

open Finset Exponent Exponent.Count Exponent.Nearest Tier Budget Orders Short Transverse ContactOrder Breadth Paths
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H K M R c ε η δ ξ z : ℝ} {N : R3} {χ : Option ℕ}
variable {P : Angles (some d)} {R₀ : Paths.Rule}

open Precision

theorem samples (χ : Option ℕ) :
    Guard.Bound (χ:=χ) Precision.law.applies (Rate .height 1) := by
  refine StationRules.reduce _ _ ?_
  intro d P c ε η J cfg
  have p := cfg.setup
  have pc : 0 < Stations.factor J := mul_pos (by norm_num) p.jp
  let M := 2*Falling.threshold P
  have pm : 0 < M := mul_pos two_pos (Falling.threshold_pos _)
  obtain ⟨k,cost₀⟩ := plenty p.ph (Falling.amount P 2 (Stations.factor J*2*M))
  refine BandCost.layers cfg.prepared (Rate.const (shades k 1)) ?_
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
end Voronoi.SquareBand
