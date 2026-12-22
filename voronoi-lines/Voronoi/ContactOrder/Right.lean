import Voronoi.ContactOrder.Left

/-!
# Estimates on the larger contacts and their slopes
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
variable {τ : ℝ}

theorem Partner.lower (p : Partner g.N g.e X d) (q : 0 < d) :
    1/400 ≤ d*‖Height.slope g.N X‖ := by
  have x := abs_real_inner_le_norm (Height.h g.N X) g.e
  rw [g.norme,mul_one] at x
  have eq : inner ℝ (Height.h g.N X) g.e = inner ℝ g.e X := by
    rw [horizontal,inner_sub_left,real_inner_smul_left,g.Ne,mul_zero,sub_zero,real_inner_comm]
  rw [eq] at x
  have y := p.front.trans ((le_abs_self _).trans x)
  have h := p.high
  have t := (show 0 < 1/5*d^2 by positivity).trans_le p.low
  rw [Height.slope,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (inv_pos.mpr t)]
  field_simp
  linarith only [h,mul_le_mul_of_nonneg_left y q.le,sq_nonneg d]

variable {v : Street P H F L η c f o g G ξ ω τ ρ ζ}

namespace Display
open Street
variable (a : Display v m)

theorem larger (w : a.visit.Window X) (j : G.J) :
    ‖Height.h g.N ((a.graph.B j).foot X)-Height.h g.N (a.visit.ref j)‖ ≤
      14*ρ*a.visit.scale j ∧
    |Height.z g.N ((a.graph.B j).foot X)-Height.z g.N (a.visit.ref j)| ≤
      26*ρ*(a.visit.scale j)^2 := by
  have t := v.scene.proj_tweak a.tweak (v.links _ (v.mem (member j))) _
    (v.scene.other_tilt (v.seen (member j)) (v.near (member j)))
    (by linarith only [v.small,v.scene.good] : 1000*η ≤ 2*ρ) (a.inside w)
  have m : (a.graph.B j).foot X =
      (a.Z.1 (G.j j)).foot (X+P.Q f o)-P.Q f o := by
    simpa only [add_sub_cancel_right] using translate_foot a.good.sites (P.Q f o) (X+P.Q f o) (G.j j)
  have e : a.visit.ref j = P.Q (v.anchor j) (!o)-P.Q f o := rfl
  rw [m,e,← map_sub,← map_sub,sub_sub_sub_cancel_right]
  rw [← v.second]
  exact ⟨(h_bound g.normN _).trans (t.1.trans_eq (by change _ = _ * P.D (v.anchor j); ring)),t.2.trans_eq (by change _ = _ * P.D (v.anchor j)^2; ring)⟩

theorem ref_size (j : G.J) : ‖Height.h g.N (a.visit.ref j)‖ ≤ 6*a.visit.scale j :=
  ((h_bound g.normN _).trans (v.partner j).size).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (a.visit.scale_pos j).le)

theorem ref_low (j : G.J) : 2*(1/400)*(a.visit.scale j)^2 ≤ Height.z g.N (a.visit.ref j) :=
  (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ)*(1/400) ≤ 1/5)
    (sq_nonneg _)).trans (v.partner j).low

theorem slope (j : G.J) : a.visit.scale j*‖a.visit.L j‖ ≤ 1200 := by
  have y := slope_size (a.visit.scale_pos j) (by norm_num : (0:ℝ) < 2*(1/400))
    (a.ref_low j) (a.ref_size j)
  exact y.trans (by norm_num)

theorem short : a.visit.Small := by
  exact ⟨fun j => v.scene.cap _ (v.seen (member j)),
    fun j => (v.partner j).lower (a.visit.scale_pos j)⟩

end Display

end
end Voronoi.ContactOrder
