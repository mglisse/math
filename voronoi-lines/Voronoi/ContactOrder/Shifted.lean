import Voronoi.ContactOrder.Trial

/-!
# Horizontal and vertical coordinates at selected wins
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
variable {f v : Edge S} {c o j' : Bool} {g : Frame R3} {O N X Y T : R3} {ρ ξ ζ ω θ : ℝ}

structure FarFoot (N E Q : R3) (d : ℝ) : Prop where
  size : ‖Q‖ ≤ 3*d
  front : 1/3*d ≤ inner ℝ E Q
  low : 1/6*d^2 ≤ Height.z N Q
  high : Height.z N Q ≤ 2*d^2

theorem FarFoot.upper (l : FarFoot N T X d) (n : ‖T‖ = 1) : inner ℝ T X ≤ 3*d := by
  have v := abs_real_inner_le_norm T X
  rw [n,one_mul] at v
  exact (le_abs_self _).trans (v.trans l.size)

abbrev proj (S : Sample R3 (some d₀)) (e : Edge S) (a : Bool) (O X : R3) :=
  (S.L (site e a)).foot X-O

open Exposure
variable {Z : Layout S}

namespace Scene
variable (u : Scene P H L η c f o g)
include u

theorem proj_move (l : Link P H f e) (j) (v : |Height.z g.N (S.L (site e j)).u| ≤ 2*P.D e)
    (small : 1000*η ≤ ρ) (win : Window g.N (P.Y f) (P.D f) ρ X) :
    ‖(S.L (site e j)).foot X-P.Q e j‖ ≤ 6*ρ*P.D e ∧
    |Height.z g.N ((S.L (site e j)).foot X-P.Q e j)| ≤ 12*ρ*P.D e^2 :=
  (win.scale l.longer).move ((u.initial l small).scale l.longer) g.normN v

theorem proj_tweak (w : Tweak Z P f g η ρ)
    (l : Link P H f e) (j) (v : |Height.z g.N (S.L (site e j)).u| ≤ 2*P.D e)
    (small : 1000*η ≤ ρ) (win : Window g.N (P.Y f) (P.D f) ρ X) :
    ‖(Z.1 (site e j)).foot X-P.Q e j‖ ≤ 7*ρ*P.D e ∧
    |Height.z g.N ((Z.1 (site e j)).foot X-P.Q e j)| ≤ 13*ρ*P.D e^2 := by
  obtain ⟨x,y⟩ := u.proj_move l j v small win
  obtain ⟨s,t⟩ := u.nudged w l win (site e j)
  rw [← sub_add_sub_cancel _ ((S.L (site e j)).foot X) (P.Q e j),map_add]
  exact ⟨(norm_add_le _ _).trans (by linarith only [s,x]),
    (abs_add_le _ _).trans (by linarith only [t,y])⟩

theorem root_link : Link P H f f :=
  Link.direct u.root (u.positive u.root) u.root (a:=o) rfl le_rfl

theorem small_end (z : Tweak Z P f g η (1/100000)) (tiny : 1000*η ≤ 1/100000) (win : Window g.N (P.Y f) (P.D f) (1/100000) X) :
    ‖(Z.1 (site f o)).foot X-P.Q f o‖ ≤ P.D f/100 ∧
    |Height.z g.N ((Z.1 (site f o)).foot X-P.Q f o)| ≤ P.D f^2/100 := by
  have p := u.positive u.root
  have v := u.reference.tilt.trans (by linarith only [p] : (0:ℝ) ≤ 2*P.D f)
  have w := u.proj_tweak z u.root_link _ v tiny win
  constructor <;> linarith only [w.1,w.2,p,sq_nonneg (P.D f)]

theorem far_end (z : Tweak Z P f g η (1/100000)) (l : Link P H f e) (v : AtZero P g.N (P.Q f o) e a (P.D e/100))
    (tiny : 1000*η ≤ 1/100000) (win : Window g.N (P.Y f) (P.D f) (1/100000) X) :
    FarFoot g.N (axisFrom g o a) ((Z.1 (site e (!a))).foot X-P.Q f o) (P.D e) := by
  have r := u.partner l.mem v
  have p := u.positive l.mem
  obtain ⟨x,y⟩ := u.proj_tweak z l _ (u.other_tilt l.mem v) tiny win
  let U := (Z.1 (site e (!a))).foot X
  have t := abs_real_inner_le_norm (axisFrom g o a) (U-P.Q e (!a))
  rw [axis_unit,one_mul] at t
  change FarFoot _ _ (U-_) _
  rw [← sub_add_sub_cancel U (P.Q e (!a)) (P.Q f o)]
  constructor
  · exact (norm_add_le _ _).trans (by linarith only [x,r.size,p])
  · rw [inner_add_right]
    linarith only [(abs_le.mp t).1,x,p,r.front]
  · rw [map_add]
    linarith only [(abs_le.mp y).1,r.low,sq_nonneg (P.D e)]
  · rw [map_add]
    linarith only [(abs_le.mp y).2,r.high,sq_nonneg (P.D e)]

end Scene

end
end Voronoi.ContactOrder
