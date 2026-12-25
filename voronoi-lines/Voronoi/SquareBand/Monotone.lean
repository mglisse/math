import Voronoi.SquareBand.Square

/-!
# A companion estimate when large drops of the pressure are excluded
-/

namespace Voronoi.SquareBand

open Finset Exponent Exponent.Count Exponent.Nearest Tier Budget Orders Short Transverse ContactOrder Breadth Paths
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H K M R c ε η δ ξ z : ℝ} {N : R3} {χ : Option ℕ}
variable {P : Angles (some d)} {R₀ : Paths.Rule}

open Stations

theorem monotone (χ : Option ℕ) (pk : 2 ≤ K) :
    Guard.Bound (χ:=χ) (Stations.law K).applies (Rate .height 1) := by
  refine StationRules.reduce _ _ ?_
  intro d P c ε η J cfg
  have p := cfg.setup
  have hp : 0 < K := by linarith only [pk]
  have pc : 0 < factor J := mul_pos (by norm_num) p.jp
  obtain ⟨k,cost₀⟩ := plenty p.ph (Falling.amount P K (factor J*K))
  refine BandCost.layers cfg.prepared (Rate.const (shades k 1)) ?_
  rintro S ⟨a,t,q,⟨d,w,m₀,ok⟩,U,cap⟩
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
  refine Falling.Arranged.across hp pc ?_
  intro i mi j mj u
  obtain ⟨r,_,y⟩ := diam _ mi _ mj u
  have lo := ok _ (b mi) _ (b mj) (by
    rw [(m₀ _ (b mi)).1,(m₀ _ (b mj)).1]
    exact r.le)
  rw [(m₀ _ (b mi)).2.2,(m₀ _ (b mj)).2.2] at lo
  exact ⟨lo,(mul_le_mul_of_nonneg_left (Falling.ends P (b mi)).2
    (mul_pos pc hp).le).trans y⟩

end
end Voronoi.SquareBand
