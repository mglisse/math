import Voronoi.ContactOrder.Slice
import Voronoi.Exponent.Extremes

/-!
# Reading the scale on the original right label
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

/-- The measuring point need not be a win for this particular line. -/
def price (P : ListData S b K) (f : Edge S) (o : Bool) (x : S.label) :=
  ‖(S.L x).foot (P.Y f)-P.Q f o‖

namespace Street
variable (v : Street P H F L η c f o g G ξ ω τ ρ ζ)
include v

theorem read (m : e ∈ F) :
    P.D e/3 ≤ price P f o (site e (!o)) ∧ price P f o (site e (!o)) ≤ 3*P.D e := by
  have l := v.links _ m
  have w := (v.cluster _ m).weaken (show ρ/2*P.D f ≤ P.D e/100 by
    linarith only [mul_le_mul_of_nonneg_right v.acc.small v.pd.le,
      l.longer,v.pd])
  have orig := (v.scene.tweak (by norm_num : (0:ℝ) < 1/100000)).self_of_nhds
  have t := v.scene.far_end orig l w (by linarith only [v.acc.small,v.small])
    (v.scene.initial v.scene.root_link (by linarith only [v.acc.small,v.small]))
  change FarFoot g.N (axisFrom g o o) (proj S e (!o) (P.Q f o) (P.Y f)) (P.D e) at t
  have q := abs_real_inner_le_norm (axisFrom g o o) (proj S e (!o) (P.Q f o) (P.Y f))
  rw [axis_unit,one_mul] at q
  exact ⟨le_trans (by linarith only [t.front] : P.D e/3 ≤ inner ℝ (axisFrom g o o)
    (proj S e (!o) (P.Q f o) (P.Y f))) ((le_abs_self _).trans q),t.size⟩

theorem anchor_price (j : G.J) :
    P.D (v.anchor j)/3 ≤ price P f o (G.j j) ∧ price P f o (G.j j) ≤ 3*P.D (v.anchor j) := by
  rw [← v.second]
  exact v.read (v.mem _)

theorem extreme (cuts : Local.AnnularCuts R3 0 n) (many : Tall.count 0 n+1+Exposure.loss d₀ (Exposure.cap 0) ≤ b)
    (gap : 16 ≤ ω*(K/4)) (wide : 80000 ≤ ξ^2*(K/4)) (y : S.label) (U : Finset S.label)
    (hit : ∀ x ∈ U, ∃ e ∈ F, site e o = x ∧ site e (!o) = y ∧
      ∃ w ∈ F, site w o = x ∧ 1000000000*P.D e ≤ P.D w) : U.card ≤ 2 := by
  obtain ⟨t,z,g⟩ := v.order cuts many gap wide
  refine G.extremes (fun x y => 100000000*price P f o x ≤ price P f o y)
    t z ?_ y U ?_
  · intro i j p
    refine g i j ?_
    linarith only [(v.anchor_price i).1,(v.anchor_price j).2,p,
      v.scene.positive (v.seen (member i))]
  intro x h
  obtain ⟨e,m,rfl,rfl,w,r,a,l⟩ := hit x h
  refine ⟨v.has e m,site w (!o),?_,?_⟩
  · rw [← a]; exact v.has w r
  linarith only [(v.read m).2,(v.read r).1,l,v.scene.positive (v.links _ m).mem]

end Street

end
end Voronoi.ContactOrder
