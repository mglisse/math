import Voronoi.ContactOrder.Displacements

/-!
# Movement of any nearly horizontal line within a window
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

def Window (N O : R3) (d ρ : ℝ) (X : R3) :=
  ‖Height.h N (X-O)‖ ≤ ρ*d ∧ |Height.z N (X-O)| ≤ ρ

theorem Window.scale (p : Window N O d ρ X) (m : d ≤ s) : Window N O s ρ X :=
  ⟨p.1.trans (mul_le_mul_of_nonneg_left m ((abs_nonneg _).trans p.2)),p.2⟩

theorem Window.diff (p : Window N O d ρ X) (q : Window N O d ρ Y) : Window N Y d (2*ρ) X := by
  unfold Window
  rw [← sub_sub_sub_cancel_right X Y O,map_sub (Height.h N) (X-O) (Y-O),map_sub (Height.z N) (X-O) (Y-O)]
  exact ⟨(norm_sub_le _ _).trans (by linarith only [p.1,q.1]),
    (abs_sub _ _).trans (by linarith only [p.2,q.2])⟩

theorem Window.move (p : Window N O d ρ X) (q : Window N O d ρ Y)
    (n : ‖N‖ = 1) {i : Site R3} (a : |Height.z N i.u| ≤ 2*d) :
    ‖i.foot X-i.foot Y‖ ≤ 6*ρ*d ∧ |Height.z N (i.foot X-i.foot Y)| ≤ 12*ρ*d^2 := by
  have b := p.diff q
  have v := station_change n i X Y
  have j := (abs_nonneg _).trans a
  have t : |i.station X-i.station Y| ≤ 6*ρ*d := by
    linarith only [v,b.1,mul_le_mul a b.2 (abs_nonneg _) j]
  have eq : i.foot X-i.foot Y = (i.station X-i.station Y) • i.u := by
    rw [Site.foot,Site.foot,Site.atStation,Site.atStation,add_sub_add_left_eq_sub,sub_smul]
  rw [eq,norm_smul,Real.norm_eq_abs,i.unit,mul_one,map_smul,smul_eq_mul,abs_mul]
  exact ⟨t,(mul_le_mul t a (abs_nonneg _) ((abs_nonneg _).trans t)).trans_eq (by ring)⟩

namespace Scene
variable (u : Scene P H L η c f o g)
include u

theorem initial (p : Link P H f e) (l : 1000*η ≤ ρ) :
    Window g.N (P.Y f) (P.D f) ρ (P.Y e) := by
  obtain ⟨x,y⟩ := u.linked p
  have m := mul_le_mul_of_nonneg_right l (u.positive u.root).le
  refine ⟨by linarith only [x,m,u.core_small,P.A.core_pos],?_⟩
  apply le_of_mul_le_mul_right _ (u.positive u.root)
  linarith only [y,m,u.core_small,P.A.core_pos]

theorem outer_window (p : Link P H f e) (k) (l : 1000*η ≤ ρ) :
    Window g.N (P.Y f) (P.D f) ρ (P.X e k) := by
  obtain ⟨x,y⟩ := u.displacement p k
  have low := mul_le_mul_of_nonneg_right u.tiny (norm_nonneg (P.V e k c))
  have m := mul_le_mul_of_nonneg_right l (u.positive u.root).le
  constructor
  · have v := (norm_sub_norm_le _ _).trans x
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),g.normT,mul_one] at v
    linarith only [v,low,m,u.size p k,norm_nonneg (P.V e k c)]
  apply le_of_mul_le_mul_right _ (u.positive u.root)
  linarith only [y,low,m,u.size p k,norm_nonneg (P.V e k c)]

end Scene

end
end Voronoi.ContactOrder
