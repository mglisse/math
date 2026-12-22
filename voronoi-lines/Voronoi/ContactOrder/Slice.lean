import Voronoi.ContactOrder.Right

/-!
# The second test uses the existing comparison argument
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

variable {v : Street P H F L η c f o g G ξ ω τ ρ ζ}

namespace Display
open Street
variable (a : Display v m)

theorem chord (x : a.visit.Window X) (y : a.visit.Window Y) (i : G.I) (j : G.J) :
    Approx g.N ((a.graph.B j).foot X-
      (a.graph.A i).foot Y) (a.visit.L j) (a.visit.error j) := by
  have b := a.visit.scale_pos j
  have r := v.acc.pr
  have small := a.smaller y i
  have large := a.larger x j
  refine approximate_chord b (by norm_num : (0:ℝ) < 1/400) (by positivity : 0 ≤ 40*ρ)
    (by linarith only [v.acc.small]) (a.ref_low j) (a.ref_size j) ?_ ?_ ?_ ?_
  · linarith only [large.1,mul_pos r b]
  · linarith only [large.2,mul_pos r (sq_pos_of_pos b)]
  · exact small.1.trans (mul_le_mul_of_nonneg_left (a.visit.scale_min j) (by positivity))
  · exact small.2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ a.visit.pd.le (a.visit.scale_min j) 2) (by positivity))

theorem valid : a.visit.Valid := by
  refine ⟨g.normN,a.slant,?_,?_,a.at_root,a.allowed 0,fun k => a.allowed k.succ,
    fun _ => a.height,fun x y => a.chord x y,a.slope⟩
  · change 1/3 ≤ a.visit.z0
    linarith only [(abs_le.mp a.altitude).1,(v.scene.start v.scene.root).1,v.acc.small]
  · rw [a.root,(v.scene.move_origin _).1]
    linarith only [(a.close 0 v.base).1,mul_pos v.acc.pr v.pd]

end Display

namespace Street
variable (v : Street P H F L η c f o g G ξ ω τ ρ ζ)

theorem order (cuts : Local.AnnularCuts R3 0 n) (many : Tall.count 0 n+1+Exposure.loss d₀ (Exposure.cap 0) ≤ b)
    (gap : 16 ≤ ω*(K/4)) (wide : 80000 ≤ ξ^2*(K/4)) :
    ∃ t : G.edge → ℝ, Comparisons.Consecutive G.edges t G.l ∧
      ∀ i j : G.J, 10000000*P.D (v.anchor i) ≤ P.D (v.anchor j) →
        Height.Split G.edges t G.m i j :=
  by
    have big : 8 ≤ K := by
      have q := pow_le_one₀ v.acc.px.le v.acc.tiny (n:=2)
      have p := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) wide) (sq_nonneg _)
      linarith only [wide,mul_le_mul_of_nonneg_right q p.le]
    obtain ⟨a⟩ := v.display big many
    exact Visit.slice a.valid a.short v.acc a.rays gap wide cuts le_rfl

end Street

end
end Voronoi.ContactOrder
