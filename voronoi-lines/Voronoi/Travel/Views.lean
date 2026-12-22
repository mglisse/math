import Voronoi.Travel.Scene

/-!
# Reading angular separation or separation of radii
-/

namespace Voronoi.Travel

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}
variable {signs : Bool → Bool} {V₀ W₀ : R3} {B₀ : ℕ}
variable {p : Polar.Test R3 q χ} {g : Finset S.label → Finset S.label}
variable {z₀ : Finset S.label → R3} {b₁ : ℕ}
variable {r₁ : ℝ} {a₁ : Annuli b₁ K}

def radius (S : Sample R3 χ) (D : ℝ) (z : Finset S.label → R3)
    (g : Finset S.label → Finset S.label) (j i : Finset S.label) :=
  dist (key S D z g i) (key S D z g j)

namespace Scene
variable (h : Scene p S T D U z₀ g)
include h

theorem far (mi : i ∈ S.M) (mj : j ∈ S.M) (d : r₁ = radius S D z₀ g j i)
    (low : 100*scale S D j ≤ r₁) (high : Width.cut p*scale S D i ≤ r₁)
    (mx : x ∈ i) :
    Grouping.Angle (z₀ (g j)) (S.X i) (S.L x) r₁ (S.r i) p.δ ∧ 4*r₁ ≤ p.δ := by
  have pi := scale_pos h.pos _ mi
  have big := mul_le_mul_of_nonneg_right (Width.pos_cut p) pi.le
  have pt : 0 < r₁ := by linarith only [big,high,pi]
  have z := h.grid.mem _ mj
  have l := h.grid.minimal _ mj
  unfold small at l
  let Y := normal S i x
  let N := z₀ (g j)
  let A := key S D z₀ g i
  let B := key S D z₀ g j
  have f : dist Y A ≤ 3*scale S D i := h.near mi mx
  have u : dist N B = scale S D (g j) := Width.dev (h.unit _ z) (scale_pos h.pos _ z)
  have v : |dist Y N - dist A B| ≤ dist Y A + dist N B := by
    rw [abs_le]
    constructor <;> linarith only [dist_triangle_left A B Y,dist_triangle Y N B,
      dist_triangle Y A N,dist_triangle_right A N B]
  change r₁ = dist A B at d
  have a : 9*r₁/10 ≤ dist Y N ∧ dist Y N ≤ 11*r₁/10 := by
    obtain ⟨v₁,v₂⟩ := abs_le.mp v
    constructor <;> linarith only [v₁,v₂,d,big,low,high,l,f,u,pt]
  have bound : 4*r₁ ≤ p.δ := by
    obtain ⟨y,hy,e⟩ := h.head _ z
    have ne : dist Y N ≤ p.δ/8 := by
      unfold N
      rw [e,dist_eq_norm]
      exact h.common _ mi _ mx _ z _ hy
    linarith only [ne,a.1,p.pos]
  have r := S.positive_r _ mi
  refine ⟨Grouping.angle_of_width (h.unit _ z) r pt (by linarith only [bound,p.small])
    p.pos p.small ((S.s.mark _ mi).radius _ mx) ?_ p.enough (h.box _ mi _ mx),bound⟩
  rw [Site.normal_offset _ _ _ r]
  unfold Width.cut scale at high
  rw [← mul_div_assoc,div_le_iff₀ r] at high
  unfold Y N normal at a
  exact ⟨by linarith only [high,mul_pos r pt],
    by linarith only [mul_le_mul_of_nonneg_left a.1 r.le],
    by linarith only [mul_le_mul_of_nonneg_left a.2 r.le]⟩

theorem gap (mi : i ∈ S.M) (mj : j ∈ S.M)
    (pj : 0 < radius S D z₀ g k j)
    (mk : k ∈ S.M) (wide : 10000000000000000000*Width.cut p ≤ K)
    (low : radius S D z₀ g k i ≤ Width.cut p*scale S D i)
    (jump : K*radius S D z₀ g k j ≤ radius S D z₀ g k i) :
    10000000000000000*S.r i ≤ S.r j := by
  have b : scale S D j ≤ 400*radius S D z₀ g k j := h.ratio mj mk pj
  have l : 0 < Width.cut p := by linarith only [Width.pos_cut p]
  have u : 10000000000000000*scale S D j ≤ scale S D i := by
    apply le_of_mul_le_mul_left _ l
    linarith only [mul_le_mul_of_nonneg_left b l.le,
      mul_le_mul_of_nonneg_right wide pj.le,jump,low,mul_pos l pj]
  unfold scale at u
  rw [← mul_div_assoc,div_le_div_iff₀ (S.positive_r _ mj) (S.positive_r _ mi)] at u
  exact le_of_mul_le_mul_left (by linarith only [u] :
    D*(10000000000000000*S.r i) ≤ D*S.r j) h.pos

theorem together (mi : i ∈ S.M) (mj : j ∈ S.M)
    (low : radius S D z₀ g k i ≤ Width.cut p*scale S D i)
    (low' : radius S D z₀ g k j ≤ Width.cut p*scale S D j)
    (jump : 10000000000000000*S.r i ≤ S.r j) : Pace S T i j := by
  have r := S.positive_r _ mi
  have d := h.pos
  have bound := mul_le_mul_of_nonneg_right (Width.pos_cut p) d.le
  refine ⟨fun x hx hy => ⟨mi,mj,hx,hy,jump,?_,?_⟩⟩
  · have u : scale S D j ≤ scale S D i :=
      div_le_div_of_nonneg_left d.le r (by linarith only [r,jump])
    have e (i) (mi : i ∈ S.M) (hx : x ∈ i)
        (l : radius S D z₀ g k i ≤ Width.cut p*scale S D i) :
        dist (normal S i x) (key S D z₀ g k) ≤ (3+Width.cut p)*scale S D i := by
      refine (dist_triangle _ (key S D z₀ g i) _).trans ?_
      unfold radius at l
      linarith only [h.near mi hx,l]
    have w := (e j mj hy low').trans (mul_le_mul_of_nonneg_left u
      (by linarith only [Width.pos_cut p] : 0 ≤ 3+Width.cut p))
    have v := (dist_triangle_right (normal S i x) (normal S j x) (key S D z₀ g k)).trans
      (add_le_add (e i mi hx low) w)
    rw [scale,← mul_div_assoc,← add_div,le_div_iff₀' r,dist_eq_norm] at v
    linarith only [v,h.cost,bound,d]
  linarith only [norm_sub_le (S.Q j x) (S.Q i x),h.box _ mi _ hx,h.box _ mj _ hy,h.cost,bound,d]

end Scene

end
end Voronoi.Travel
