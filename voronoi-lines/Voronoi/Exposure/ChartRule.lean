import Voronoi.Exposure.Chart

/-!
# Choosing the chart precision and charging the failed rows
-/

namespace Voronoi.Exposure

open Finset Exponent Exponent.Nearest Set Filter
open scoped Classical Topology
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

open Count

variable {S : Sample R3 (some d)} {W T U V : Finset S.label} {i j k l : S.label}
variable {Y : Layout S} {h : S.Hit W i j}
variable {q : ℕ} {safe : Safety S} {G : TestGraph S q} {e : G.edge}

open Local
variable {κ ε δ : ℝ} {O T P U X : R3} {A : Annuli n κ} {s : Scale R3}

open Log
variable {K γ J μ ξ u v : ℝ} {D : ℕ} {f : Frame R3} {Q R B : R3}

namespace Chart

theorem uniform (d : ℕ) (cuts : AnnularCuts R3 q D) (seed : Frame R3) (big : 1 ≤ K) :
    ∃ μ, Log.Chart.Test R3 q (charge q D d) K μ (some d) := by
  have pk := zero_lt_one.trans_le big
  obtain ⟨J,c⟩ := margin K pk (one_div_pos.mpr pk)
  have bj := big.trans c.big
  obtain ⟨ε,t⟩ := Tight.uniform cuts (by linarith : 1 ≤ J+1) (show 0 < 1/(2*K^2) by positivity)
  have pe : 0 < ε/4 := by linarith only [t.pos]
  obtain ⟨L,f⟩ := margin K pk pe
  have bl := big.trans f.big
  obtain ⟨δ,u⟩ := Distant.uniform cuts (by linarith : 1 ≤ L+1)
  obtain ⟨ξ,px,a⟩ := chart_precision K (pk.trans_le c.big) pe (by linarith only [t.small])
  obtain ⟨η,py,b⟩ := chart_precision K (pk.trans_le f.big) (half_pos u.pos)
    (by linarith only [u.small])
  have p := lt_min px py
  have ac := a p (min_le_left _ _)
  have af := b p (min_le_right _ _)
  refine ⟨_,p,af.cap.trans af.small,?_⟩
  intro S s i T B κ n A x y pn hit
  rcases le_total ‖s.P (S.grad s i x-S.grad s i y)‖ (ε/4) with h|h
  · exact close seed hit pn t ac c h
  · exact separated seed hit pn u af f h

theorem rule (d : ℕ) (cuts : AnnularCuts R3 q D) (big : 1 ≤ K) :
    ∃ n l κ, ∀ u, ChartRule R3 u n l K κ (some d) := by
  obtain ⟨μ,t⟩ := uniform d cuts Frame.euclidean big
  obtain ⟨m,c,h⟩ := mesh R3 K (half_pos t.pos)
  obtain ⟨κ,p⟩ := spacing K t.pos t.small
  exact ⟨_,_,κ,fun _ => Log.Chart.rule t le_rfl p (fun S s O B => chart_code S s O B big t.pos c h)
    (Nat.lt_succ_self _)⟩

end Chart

end
end Voronoi.Exposure
