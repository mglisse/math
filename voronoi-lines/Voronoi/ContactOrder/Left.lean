import Voronoi.ContactOrder.Visit

/-!
# Uniform control of the smaller contacts throughout the window
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {d₀ : ℕ}
variable {S : Sample R3 (some d₀)} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r δ η : ℝ}
open Endpoint Timeline
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}

open Height
variable {f : Edge S} {c o j' : Bool} {g : Frame R3} {O N X Y T : R3} {ρ ξ ζ ω θ : ℝ}
variable {G : TestGraph S 0}
open NearFoot
open Exposure Filter
open scoped Topology
variable {τ : ℝ}
variable {v : Street P H F L η c f o g G ξ ω τ ρ ζ}

namespace Street
variable (v : Street P H F L η c f o g G ξ ω τ ρ ζ)
include v

theorem left_at (i : G.I) (l : ρ/2 ≤ t)
    (win : Window g.N (P.Y f) (P.D f) t X) :
    ‖(G.A i).foot X-P.Q f o‖ ≤ ρ*P.D f+6*t*P.D f ∧
    |Height.z g.N ((G.A i).foot X-P.Q f o)| ≤ 2*(ρ*P.D f)^2+12*t*(P.D f)^2 := by
  obtain ⟨j,rfl⟩ := G.usedL i
  have a := (v.cluster _ (v.mem j)).weaken
    (by linarith only [mul_pos v.acc.pr v.pd] : ρ/2*P.D f ≤ ρ*P.D f)
  have fine : |Height.z g.N (S.L (site (v.src j) o)).u| ≤ 2*P.D f :=
    a.tilt.trans (mul_le_mul_of_nonneg_right (by linarith only [v.acc.small]) v.pd.le)
  have b := v.scene.initial (v.links _ (v.mem j)) (by linarith only [v.small,l,v.scene.good] : 1000*η ≤ t)
  have h := win.move b g.normN fine
  let Q := P.Q (v.src j) o
  have d : ‖(S.L (site (v.src j) o)).foot X-Q‖ ≤ 6*t*P.D f := h.1
  have y : |Height.z g.N ((S.L (site (v.src j) o)).foot X-Q)| ≤ 12*t*P.D f^2 := h.2
  change ‖(S.L (G.x j)).foot X-_‖ ≤ _ ∧ |Height.z g.N ((S.L (G.x j)).foot X-_)| ≤ _
  rw [← v.left,← sub_add_sub_cancel _ Q (P.Q f o),map_add]
  exact ⟨(norm_add_le _ _).trans ((add_le_add d a.foot).trans_eq (add_comm _ _)),
    (abs_add_le _ _).trans ((add_le_add y (v.scene.near_alt (v.seen j) a)).trans_eq (add_comm _ _))⟩

end Street

namespace Display
open Street
variable (a : Display v m)

theorem slant (i : G.I) :
    |Height.z g.N (a.graph.A i).u| ≤ ρ*P.D f := by
  obtain ⟨j,rfl⟩ := G.usedL i
  have t := (z_bound g.normN _).trans (a.direction (G.x j))
  rw [map_sub] at t
  change |Height.z g.N (a.Z.1 (G.x j)).u| ≤ _
  rw [← v.left] at t ⊢
  have b := (v.cluster _ (v.mem j)).tilt
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp t).1,(abs_le.mp t).2,(abs_le.mp b).1,(abs_le.mp b).2]

theorem moved (i : G.I) (l : ρ/2 ≤ t) (h : t ≤ 2*ρ)
    (win : Window g.N (P.Y f) (P.D f) t X) :
    ‖(a.graph.A i).foot (X-P.Q f o)‖ ≤ 3*ρ*P.D f+6*t*P.D f ∧
    |Height.z g.N ((a.graph.A i).foot (X-P.Q f o))| ≤
      2*ρ*P.D f^2+2*(ρ*P.D f)^2+12*t*(P.D f)^2 := by
  have b := v.left_at i l win
  have w : Window g.N (P.Y f) (P.D f) (2*ρ) X :=
    ⟨win.1.trans (mul_le_mul_of_nonneg_right h v.pd.le),win.2.trans h⟩
  have u := v.scene.nudged a.tweak v.scene.root_link w (G.i i)
  have e : (a.graph.A i).foot (X-P.Q f o) = (a.Z.1 (G.i i)).foot X-P.Q f o :=
    translate_foot a.good.sites _ _ _
  rw [e,← sub_add_sub_cancel _ ((G.A i).foot X) (P.Q f o),map_add]
  exact ⟨(norm_add_le _ _).trans ((add_le_add u.1 b.1).trans_eq (by ring)),
    (abs_add_le _ _).trans ((add_le_add u.2 b.2).trans_eq (by ring))⟩

theorem at_root (i : G.I) : ‖(a.graph.A i).foot a.visit.root‖ ≤ 6*(ρ*P.D f) := by
  have p := a.moved i le_rfl (by linarith only [v.acc.pr]) (a.close 0 v.base)
  rw [a.root]
  linarith only [p.1]

theorem smaller (w : a.visit.Window X) (i : G.I) :
    ‖Height.h g.N ((a.graph.A i).foot X)‖ ≤ 40*ρ*P.D f ∧
    |Height.z g.N ((a.graph.A i).foot X)| ≤ 40*ρ*(P.D f)^2 := by
  have b := a.moved i (by linarith only [v.acc.pr]) le_rfl (a.inside w)
  rw [add_sub_cancel_right] at b
  refine ⟨((h_bound g.normN _).trans b.1).trans ?_,b.2.trans ?_⟩
  · linarith only [mul_pos v.acc.pr v.pd]
  have p := mul_pos v.acc.pr (sq_pos_of_pos v.pd)
  linarith only [p,mul_le_mul_of_nonneg_right v.acc.small p.le]

end Display

end
end Voronoi.ContactOrder
