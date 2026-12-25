import Voronoi.StationRules.Range

/-!
# Choosing the constants before the sample
-/

namespace Voronoi.StationRules

open Finset Exponent Exponent.Count Exponent.Nearest Tier Budget Orders Short Transverse ContactOrder Breadth Paths
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H K M R c ε η δ ξ z : ℝ} {N : R3} {χ : Option ℕ}
variable {P : Angles (some d)} {R₀ : Paths.Rule}

structure Ready (P : Angles (some d)) (c ε η R : ℝ) : Prop where
  setup : Setup c ε η R
  low : 100*c ≤ (P.atQ 0).δ
  small : 128000000*c ≤ 1
  thin : Falling.threshold P*c ≤ 1
  prepared : Guard.Bound (χ:=some d) (Stations.Prepared P c η R) (Rate .height 1)

theorem ready (d : ℕ) : ∃ (P : Angles (some d)) (c ε η R : ℝ), Ready P c ε η R := by
  obtain ⟨M,ξ,K,h,⟨A₀⟩⟩ := NormalRows.build d 1
  obtain ⟨P,wide,tiny⟩ := enough d (zero_lt_one.trans_le h) A₀.sizes.pos
  obtain ⟨δ,H,G,w,v⟩ := StationRows.setup
  obtain ⟨b,J,cfg⟩ := v d
  let L := Falling.threshold P
  have pl : 0 < L := Falling.threshold_pos _
  let c := min (min 1 (P.atQ 0).δ / 128000000) (min (1/L) δ)
  have pd := (P.atQ 0).pos
  have pc : 0 < c := by unfold c; positivity
  obtain ⟨e,g⟩ := le_min_iff.mp
    (show 128000000*c ≤ min 1 (P.atQ 0).δ by
      linarith only [show c ≤ min 1 (P.atQ 0).δ / 128000000 from min_le_left ..])
  obtain ⟨f,s⟩ := le_min_iff.mp (show c ≤ min (1/L) δ from min_le_right ..)
  have threshold : L*c ≤ 1 := (le_div_iff₀' pl).mp f
  have low : 100*c ≤ (P.atQ 0).δ := by linarith only [pc,g]
  obtain ⟨ε,η,R,p⟩ := Setup.make pc (by linarith only [pc,e])
  have big : 0 < H := by linarith only [cfg.big]
  let η' := min η (1/(10*H))
  have setup : Setup c ε η' R := ⟨pc,p.tiny,p.pe,p.small,lt_min p.ph (by positivity),
    by linarith only [show η' ≤ η from min_le_left ..,p.mesh],p.band⟩
  have err : 10*η'*H ≤ 1 := by
    have a : η' ≤ 1/(10*H) := min_le_right ..
    linarith only [(le_div_iff₀ (by positivity : 0 < 10*H)).mp a]
  exact ⟨P,c,ε,η',R,setup,low,e,threshold,
    StationRoots.prepared (A₀:=A₀) cfg s setup err wide tiny low e threshold⟩

end
end Voronoi.StationRules
