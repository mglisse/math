import Voronoi.Drift.Algebra

/-!
# A common line at two marks of increasing radius
-/

namespace Voronoi.Drift

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset S.label} {a t h w g : Finset S.label → ℝ}
open Breadth Paths
variable {μ b₁ : ℝ}

def slide (S : Sample R3 χ) (i j : Finset S.label) (x : S.label) := ‖S.Q j x-S.Q i x‖
def bend (S : Sample R3 χ) (i j : Finset S.label) (x : S.label) := ‖normal S j x-normal S i x‖

def fee (S : Sample R3 χ) (a : Finset S.label → ℝ) (i j : Finset S.label)
    (x : S.label) (L : ℝ) := slide S i j x + a i * (L*S.r i*bend S i j x)

structure Visit (S : Sample R3 χ) (a t : Finset S.label → ℝ)
    (i j : Finset S.label) (x : S.label) (L μ : ℝ) : Prop where
  data : Measurements S a t
  left : i ∈ S.M
  right : j ∈ S.M
  before : x ∈ i
  after : x ∈ j
  scale : Scale (S.r i) (S.r j) L
  diff : 0 ≤ μ
  low : μ ≤ L
  change : L^2 = 1+L*μ

theorem visit (p : Measurements S a t) (mi : i ∈ S.M) (mj : j ∈ S.M)
    (u : x ∈ i) (v : x ∈ j) (ord : S.r i ≤ S.r j) :
    ∃ L μ, Visit S a t i j x L μ := by
  obtain ⟨L,b⟩ := scale (S.positive_r _ mi) ord
  obtain ⟨μ,l,h,e⟩ := factors b.big
  exact ⟨L,μ,p,mi,mj,u,v,b,l,h,e⟩

namespace Visit
variable (b : Visit S a t i j x L μ)
include b

theorem ratio : (S.r j-S.r i)/S.r i = L*μ := by
  rw [← b.scale.sq,div_eq_iff b.scale.pos.ne',b.change]
  ring

theorem equal : a i*(S.r j*bend S i j x) =
    L*(a i*(L*S.r i*bend S i j x)) := by
  rw [← b.scale.sq]
  ring

theorem side : slide S i j x ≤ fee S a i j x L := by
  have v := b.data.pa _ b.left
  have l := b.scale.posL
  have r := b.scale.pos
  exact le_add_of_nonneg_right (by unfold bend; positivity)

theorem nonneg : 0 ≤ fee S a i j x L := (norm_nonneg _).trans b.side

theorem sum : slide S i j x+a i*(S.r j*bend S i j x) ≤ L*fee S a i j x L := by
  rw [b.equal,fee,mul_add]
  exact add_le_add (le_mul_of_one_le_left (norm_nonneg _) b.scale.big) le_rfl

theorem square : fee S a i j x L ≤ slide S i j x + a i*displacement S i j := by
  have d := displacement_sq b.left b.right
  rw [← invariant b.left b.right b.before b.after,norm_sub_rev (normal S i x)] at d
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (b.scale.weight (by
    unfold bend
    rw [d]
    exact le_add_of_nonneg_left (sq_nonneg _)) (displacement_nonneg ..))
    (b.data.pa _ b.left).le)

end Visit

end
end Voronoi.Drift
