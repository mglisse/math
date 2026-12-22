import Voronoi.Aspect.Loans
import Voronoi.Aspect.Signal

/-!
# Transfer from an auxiliary ball to the selected contact
-/

namespace Voronoi.Aspect

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {z z' : S.label}
open Breadth
open Bundle (stretch expanded projection station_step measured translate perpendicular)
variable {m l₀' : ℕ}

/-- Either a large radius increase or a turn large on the scale of
both radii makes the auxiliary measurement reliable. -/
def Test (J c θ D r R s : ℝ) :=
  J*r ≤ R ∨ (4*D ≤ c*(θ*r*s) ∧ 4*D ≤ c*(θ*R*s))

private theorem compare {s d e : ℝ} (p : Setup c ε η J)
    (pt : 0 < θ) (pr : 0 < r) (pa : 0 < ρ) (pq : 0 < R) (pd : 0 < D)
    (f : r ≤ 2*ρ) (g : ρ ≤ 2*r) (de : θ*r*e ≤ η*D)
    (err : s ≤ d+e) (ds : 0 ≤ d)
    (t : Test J c θ D r R s)
    (rise : 200*(D/R) ≤ D/ρ → D/ρ ≤ 200*(θ*d)) :
    100*e ≤ d ∧ D ≤ 400*θ*r*d ∧ D/ρ ≤ 200*(θ*d) ∧
      (200*(D/R) ≤ D/ρ ∨ D/R ≤ c*(θ*d)) := by
  have pc := p.pos
  have ne : 100000*η ≤ 1 := by linarith only [p.tiny,p.ec,p.mesh]
  have fj : 400 ≤ J := by
    linarith only [p.band,mul_le_mul_of_nonneg_right p.sq p.jp.le,
      mul_le_mul_of_nonneg_right p.tiny p.jp.le]
  rcases t with h|⟨h,k⟩
  · have cmp : 200*(D/R) ≤ D/ρ := by
      rw [← mul_div_assoc,div_le_div_iff₀ pq pa]
      linarith only [mul_le_mul_of_nonneg_right (show 200*ρ ≤ R by
        linarith only [h,g,mul_le_mul_of_nonneg_right fj pr.le]) pd.le]
    have a := rise cmp
    have b : D ≤ 400*θ*r*d := by
      linarith only [(div_le_iff₀ pa).mp a,
        mul_le_mul_of_nonneg_right g (mul_nonneg pt.le ds)]
    refine ⟨?_,b,a,.inl cmp⟩
    apply le_of_mul_le_mul_left _ (mul_pos pt pr)
    linarith only [de,mul_le_mul_of_nonneg_right ne pd.le,b,pd]
  have z : 4*D ≤ θ*r*s := by
    have u := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h) pc.le
    linarith only [h,mul_le_mul_of_nonneg_right p.cap u.le]
  have low : 100*e ≤ d := by
    apply le_of_mul_le_mul_left _ (mul_pos pt pr)
    linarith only [de,mul_le_mul_of_nonneg_right ne pd.le,z,pd,
      mul_le_mul_of_nonneg_left err (mul_pos pt pr).le]
  have u : s ≤ 2*d := by linarith only [ds,err,low]
  have b : 2*D ≤ θ*r*d := by linarith only [z,mul_le_mul_of_nonneg_left u (mul_pos pt pr).le]
  refine ⟨low,by linarith only [b,pd],(div_le_iff₀ pa).mpr ?_,.inr ((div_le_iff₀ pq).mpr ?_)⟩
  · linarith only [b,mul_le_mul_of_nonneg_right f (mul_nonneg pt.le ds),pd]
  linarith only [k,mul_le_mul_of_nonneg_left u (mul_pos (mul_pos pc pt) pq).le,pd]

structure Tilt (θ D r : ℝ) (X Y V : R3) : Prop where
  size : D ≤ 1000*θ*r*‖X-Y‖
  sign : ‖X-Y‖ ≤ 8*inner ℝ V (X-Y)

theorem Push.transfer (h : Push U Z Y W c θ D (D/ρ) (D/R)) (p : Setup c ε η J)
    (pt : 0 < θ) (small : θ ≤ c) (pr : 0 < r) (pa : 0 < ρ) (pq : 0 < R) (pd : 0 < D)
    (f : r ≤ 2*ρ) (g : ρ ≤ 2*r) (de : θ*r*‖X-Z‖ ≤ η*D)
    (u : ‖U‖ = 1) (m : ‖Z‖ = 1) (n : ‖Y‖ = 1) (cap : ‖Z-Y‖ ≤ c)
    (t : Test J c θ D r R ‖X-Y‖) :
    Tilt θ D r X Y (Frame.direction W) := by
  have l := norm_sub_le_norm_sub_add_norm_sub X Z Y
  rw [add_comm] at l
  obtain ⟨e,b,a,ok⟩ := compare p pt pr pa pq pd f g de l (norm_nonneg _) t
    (h.rise p.tiny pd)
  have w := h.sign p.pos p.tiny pt small pd (div_pos pd pa) u m n cap a ok
  have q := real_inner_le_norm (Frame.direction W) (Z-X)
  rw [Frame.dir_unit (h.positive p.pos pt pd),one_mul,norm_sub_rev Z] at q
  rw [show Z-X = (Z-Y)-(X-Y) by abel,inner_sub_right] at q
  refine ⟨?_,by linarith only [w,l,q,e,norm_nonneg (Z-Y)]⟩
  have d : ‖Z-Y‖ ≤ 2*‖X-Y‖ := by
    have z := norm_sub_le_norm_sub_add_norm_sub Z X Y
    rw [norm_sub_rev Z X] at z
    linarith only [z,e,norm_nonneg (Z-Y)]
  linarith only [b,mul_le_mul_of_nonneg_left d (mul_pos pt pr).le,pd]

end
end Voronoi.Aspect
