import Voronoi.ContactOrder.Usable
import Voronoi.Exposure.Stability

/-!
# Allowing strict witnesses without changing the horizontal frame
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
variable {G : TestGraph S 0}
open Local
open Exposure Filter
open scoped Topology
variable {Z : Layout S} {safe : Safety S}

/-- The window and the entire list of distances are fixed before
the simultaneous perturbation of sites and pair witnesses. -/
structure Tweak (Z : Layout S) (P : ListData S b K) (f : Edge S)
    (g : Frame R3) (η ρ : ℝ) : Prop where
  query : ∀ W i j V k, ‖Z.2 (W,i,j,V)-S.X W‖ ≤ η*P.A.lo k
  foot : ∀ i X, Window g.N (P.Y f) (P.D f) ρ X →
    ‖(Z.1 i).foot X-(S.L i).foot X‖ ≤ ρ*P.D f^2

namespace Scene
variable (u : Scene P H L η c f o g)
include u

theorem tweak (r : 0 < ρ) : ∀ᶠ Z in 𝓝 (start S), Tweak Z P f g η ρ := by
  have t : ∀ᶠ Z in 𝓝 (start S), ∀ W i j V k, ‖Z.2 (W,i,j,V)-S.X W‖ ≤ η*P.A.lo k := by
    refine eventually_all.mpr fun W => eventually_all.mpr fun i =>
      eventually_all.mpr fun j => eventually_all.mpr fun V => eventually_all.mpr fun k => ?_
    exact near_at (b:=start S) (F:=fun Z : Layout S => Z.2 (W,i,j,V))
      (by fun_prop) (mul_pos u.good (P.A.lo_pos k))
  let R := ρ*P.D f+ρ+‖P.Y f‖
  filter_upwards [t,Exposure.projected S R (mul_pos r (pow_pos (u.positive u.root) 2))] with Z a d
  refine ⟨a,fun i X w => d i X ?_⟩
  refine (norm_le_norm_sub_add X (P.Y f)).trans (add_le_add_left ?_ _)
  rw [← Height.split g.N (X-P.Y f)]
  refine (norm_add_le _ _).trans (add_le_add w.1 ?_)
  rw [norm_smul,Real.norm_eq_abs,g.normN,mul_one]
  exact w.2

theorem adjust (w : Tweak Z P f g η ρ) (r : Retag F f o G) (i : G.edge)
    (l : Link P H f (r.src i)) (k : Fin b) :
    let X := Exposure.point Z G (P.next (r.src i) k) i
    let a := ‖P.V (r.src i) k c‖
    ‖Height.h g.N (X-P.Y f)-a • g.T‖ ≤ 2000*η*a ∧
    |Height.z g.N (X-P.Y f)| * P.D f ≤ 2000*η*a := by
  intro X a
  have close : ‖X-P.X (r.src i) k‖ ≤ η*a :=
    (w.query (P.next (r.src i) k) (G.x i) (G.y i) (labels G) k).trans (mul_le_mul_of_nonneg_left (u.length _ l.mem k c).1 u.good.le)
  obtain ⟨x,y⟩ := u.displacement l k
  have z := (z_bound g.normN _).trans close
  have h := (h_bound g.normN _).trans close
  rw [← sub_add_sub_cancel X (P.X (r.src i) k) (P.Y f),map_add,map_add,add_sub_assoc]
  have pos := mul_nonneg u.good.le (show 0 ≤ a from norm_nonneg _)
  constructor
  · exact (norm_add_le _ _).trans (by linarith only [x,h,pos])
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (u.positive u.root).le).trans ?_
  linarith only [y,pos,mul_le_mul z (u.cap f u.root) (u.positive u.root).le pos]

theorem nudged (w : Tweak Z P f g η ρ) (l : Link P H f e)
    (win : Window g.N (P.Y f) (P.D f) ρ X) (i) :
    ‖(Z.1 i).foot X-(S.L i).foot X‖ ≤ ρ*P.D e ∧
    |Height.z g.N ((Z.1 i).foot X-(S.L i).foot X)| ≤ ρ*P.D e^2 := by
  have h := w.foot i X win
  have rp := (abs_nonneg _).trans win.2
  have p := u.positive u.root
  refine ⟨h.trans (mul_le_mul_of_nonneg_left ?_ rp),
    ((z_bound g.normN _).trans h).trans (mul_le_mul_of_nonneg_left ?_ rp)⟩
  · rw [sq]
    exact (mul_le_of_le_one_left p.le ((u.cap _ u.root).trans (by norm_num))).trans l.longer
  gcongr; exact l.longer

end Scene

end
end Voronoi.ContactOrder
