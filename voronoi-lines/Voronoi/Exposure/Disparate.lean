import Voronoi.Exposure.SideChoice

/-!
# One slice on the surviving annuli of a six-edge test
-/

namespace Voronoi.Exposure

open Finset Set Filter Exponent Exponent.Nearest Exponent.Count Exponent.Height Exponent.NearFoot
open scoped Classical Topology
noncomputable section

namespace Slice

variable {α θ η κ ζ δ ρ ξ D t ω τ ε K : ℝ} {d q n b l m H : ℕ}
variable {N X O P Q : R3} {f : Frame R3}

variable {S : Sample R3 (some d)} {u : Node S N} {G : TestGraph S q} {A : Annuli n κ}
variable {o W : Finset S.label} {Y : Layout S} {safe : Safety S}
variable {a : Batch G u A D (ρ/100) (ζ/100)}
variable {i : G.I} {j : G.J} {k l : Fin n} {e : G.edge}

theorem valid (p : Prepared S N α θ o) (b : Accuracy ξ ω τ ρ ζ)
    (pk : 0 < κ) (ι : Fin (m+1) ↪o Fin n) (r : ∀ k, Ready a (ι k))
    (good : Good Y safe) (v : Fits a (ι 0) f ω Y) :
    (visit a b pk ι good v).Valid := by
  refine ⟨p.unit,fun i => (v.small i).tilt,v.low,v.near,fun i => (v.small i).near,
    ?_,?_,?_,?_,a.slope_upper p⟩
  · intro e
    exact ⟨v.box _ _,good.win (G:=G) (e:=e) (r 0 e)⟩
  · intro k e
    exact ⟨v.box _ _,good.win (G:=G) (e:=e) (r k.succ e)⟩
  · intro _ k e
    exact v.height _ e (ι.strictMono (Fin.succ_pos k))
  · intro X Z h w i j
    exact pressure (a:=a) p b.small (v.box (ι 0) a.base).1 i j (v.small i)
      (v.large j) h w

theorem order (p : Prepared S N α θ o) (tiny : θ ≤ 1/100000)
    (b : Accuracy ξ ω τ ρ ζ) (large : 1 < κ) (gap : 16 ≤ ω*(κ/4))
    (wide : 80000 ≤ ξ^2*(κ/4)) (cuts : Local.AnnularCuts R3 q H)
    (many : Tall.count q H + 1 + loss d (cap q) ≤ n)
    (axis : f.N = N) (dir : ∀ l e, ‖u.ray (a.pick l e)-f.T‖ ≤ (ω/2)/16) :
    ∃ t : G.edge → ℝ, Comparisons.Consecutive G.edges t G.l ∧
      ∀ i j, 10000000*a.scale i ≤ a.scale j → Height.Split G.edges t G.m i j := by
  obtain ⟨ι,r⟩ := pick a large many
  obtain ⟨Y,v,g⟩ := realize (fit a (ι 0) p tiny large b.pw dir)
  have pk := zero_lt_one.trans large
  let w := visit a b pk ι g v
  have sm : w.Small := ⟨a.tiny_scale p tiny,a.slope_lower p tiny⟩
  have rays : w.Rays f ω := ⟨axis,fun k e => v.along (ι k.succ) e⟩
  exact Visit.slice (valid p b pk ι r g v) sm b rays gap wide cuts le_rfl

theorem test (d : ℕ) (cuts : Local.AnnularCuts R3 q H) (b : Accuracy ξ ω τ ρ ζ)
    (large : 2 ≤ K) (gap : 16 ≤ ω*(K/4)) (wide : 80000 ≤ ξ^2*(K/4)) :
    SliceTest R3 q (Tall.count q H + loss d (cap q)) (ρ/100) (ζ/100) (ω/2) K (some d) := by
  refine ⟨by linarith only [b.pr],by linarith only [b.small],by linarith only [b.pz],
    by linarith only [b.span],by linarith only [b.zeta],half_pos b.pw,by linarith only [large],?_⟩
  intro S N G u o κ α θ D A f a p tiny le axis r
  exact order p tiny b (by linarith only [le,large])
    (gap.trans (mul_le_mul_of_nonneg_left (by linarith only [le]) b.pw.le))
    (wide.trans (mul_le_mul_of_nonneg_left (by linarith only [le]) (sq_nonneg _)))
    cuts (by omega) axis r

theorem disparate (d : ℕ) (cuts : Local.AnnularCuts R3 q H) :
    ∃ η ζ θ₀ : ℝ, 0 < η ∧ 0 < ζ ∧ ζ ≤ 1/2 ∧ 0 < θ₀ ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∃ n l K, ∀ u, Disparate R3 u n l η θ ζ K (some d) := by
  obtain ⟨ξ,ω,τ,ρ,ζ,b⟩ := accuracy
  let K := max 2 (max (64/ω) (320000/ξ^2))
  have a : max (64/ω) (320000/ξ^2) ≤ K := le_max_right _ _
  have gap : 16 ≤ ω*(K/4) := by
    linarith only [(div_le_iff₀ b.pw).mp ((le_max_left _ _).trans a)]
  have wide : 80000 ≤ ξ^2*(K/4) := by
    linarith only [(div_le_iff₀ (sq_pos_of_pos b.px)).mp ((le_max_right _ _).trans a)]
  exact side_with Frame.euclidean (test d cuts b (le_max_left _ _) gap wide)

end Slice

end
end Voronoi.Exposure
