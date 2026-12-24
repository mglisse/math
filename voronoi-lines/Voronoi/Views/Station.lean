import Voronoi.Widths.Error

/-!
# Comparing nearly axial partners without requiring comparable radii
-/

namespace Voronoi.Views

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ContactOrder hiding value angle
open Stations
variable {b : Frame R3} {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open ShortPairs Soft

variable {w b₀' : ℝ} {o : Bool}

/-- The cost of the old line with a free radius ratio. One term
uses 1/ρ, the other uses ρ. No common bound for these is needed. -/
theorem one_sided (p : 0 < L) (q : 0 < ρ)
    (b : |b₀'| ≤ L) (l : L ≤ 2*|b₀'|) (tiny : 1000000*L ≤ s)
    (extra : 1000000*L ≤ ρ*s) (u : 0 ≤ H) (v : H ≤ L)
    (h : 1000000*D*H ≤ s*L) (g : 1000000*ρ*D*σ ≤ s)
    (z : Travel.orient o b₀' ≤ 0)
    (test : 2*w*b₀'+(ρ-1)*b₀'^2 ≤ H^2/ρ+2*|b₀'| *H+2*D*(H+ρ*|b₀'| *σ)) :
    -s ≤ 1000*Travel.orient o w := by
  have sp : 0 ≤ s := by linarith only [p,tiny]
  have sq : 1000000*(H^2/ρ) ≤ s*L := by
    rw [← mul_div_assoc,div_le_iff₀ q]
    linarith only [pow_le_pow_left₀ u v 2,mul_le_mul_of_nonneg_right extra p.le]
  have a : 0 < |b₀'| := by linarith only [p,l]
  have sqb := pow_le_pow_left₀ a.le b 2
  rw [sq_abs] at sqb
  rw [mul_assoc 2,Nesting.direction z] at test
  apply le_of_mul_le_mul_right _ a
  linarith only [test,sq,h,mul_le_mul b v u p.le,
    mul_le_mul_of_nonneg_left g a.le,mul_le_mul_of_nonneg_left tiny p.le,
    mul_le_mul_of_nonneg_left l sp,mul_nonneg q.le (sq_nonneg b₀'),sqb,sq_pos_of_pos p]

/-- At the shared label each observation may have a different short
partner. The turn is measured once at each radius. -/
structure Cost (S : Sample R3 χ) (i j : Finset S.label) (x y : S.label) (s : ℝ) : Prop where
  hit : S.Hit i x y
  thin : 2*Powers.width S i x y ≤ length S i x y
  tiny : 1000000*length S i x y ≤ s
  scale : 1000000*length S i x y*S.r i ≤ S.r j*s
  shift : Powers.width S i x y + ‖S.Q j x-S.Q i x‖ * Chords.slope S x y ≤ length S i x y
  old : 1000000*S.r i*angle S i j x *
    (Powers.width S i x y + ‖S.Q j x-S.Q i x‖ * Chords.slope S x y) ≤ s*length S i x y
  next : 1000000*S.r j*angle S i j x * Chords.slope S x y ≤ s

theorem limit (f : Cost S i j x y s) (mj : j ∈ S.M) (mx : x ∈ j)
    (t₀ : Rungs.Predict S i x y o) :
    -s ≤ 1000*Travel.orient o (Travel.step S i j x) := by
  have r := S.positive_r _ f.hit.mem
  have h := div_pos (S.positive_r _ mj) r
  have q := div_mul_cancel₀ (S.r j) r.ne'
  have test := Nesting.station f.hit mj mx h q
  rw [← Chords.slope] at test
  have slip := Nesting.slip_le S i j x y
  rw [← Travel.length,← Chords.slope] at slip
  have w : 0 ≤ S.r i * angle S i j x := mul_nonneg r.le (norm_nonneg _)
  apply one_sided (ρ:=S.r j/S.r i) (H:=‖Nesting.slip S i j x y‖)
    (D:=S.r i*angle S i j x) (σ:=Chords.slope S x y)
    (length_pos f.hit) h (Nesting.short S i x y) _ f.tiny _
    (norm_nonneg _) (slip.trans f.shift) _ _ t₀ (by linarith only [test])
  · linarith only [Nesting.lost S i x y,f.thin]
  · rw [div_mul_eq_mul_div,le_div_iff₀ r]; exact f.scale
  · linarith only [mul_le_mul_of_nonneg_left slip w,f.old]
  linarith only [congrArg (fun c : ℝ => c*angle S i j x * Chords.slope S x y) q,f.next]

theorem motion (f : Cost S i j x y s) (g : Cost S j i x u c)
    (t₀ : Rungs.Predict S i x y e) (t₁ : Rungs.Predict S j x u e) :
    1000*‖S.Q j x-S.Q i x‖ ≤ max s c := by
  have a := limit f g.hit.mem g.hit.left t₀
  have d₀ := limit g f.hit.mem f.hit.left t₁
  rw [Nesting.swap S i j] at d₀
  rw [Travel.length,← abs_of_pos (show (0:ℝ) < 1000 by norm_num),← abs_mul,abs_le]
  cases e <;> simp only [Travel.orient,if_true,Bool.false_eq_true,if_false] at a d₀ <;>
    constructor <;> linarith only [a,d₀,le_max_left s c,le_max_right s c]

end
end Voronoi.Views
