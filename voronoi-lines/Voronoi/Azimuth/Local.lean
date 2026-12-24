import Voronoi.Axial.Sparse
import Voronoi.Product.Slope

/-!
# From a turn at a contact to a witness with a local origin
-/

namespace Voronoi.Azimuth

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}

open Travel Paths
variable {H₀ ℓ α β γ : ℝ} {w₀ w₁ : Finset S.label → ℝ}
variable {Q₀ : Finset S.label → R3}
variable {F₀ : Finset (Finset S.label)}

variable {p : Axial.Parameters} {C₀ : Axial.Mesh p}
variable {g : Finset S.label → Finset S.label}
variable {N₁ : Finset S.label → R3}
variable {G : S.label → S.label → Prop}
variable {sign : Finset S.label → S.label → Bool}
variable {R₀ : R3}

open Exponent.Height

theorem angle (unit : ‖N‖ = 1) (mi : i ∈ S.M) (mx : x ∈ i)
    (turn : δ = dist (normal S i x) N) (low : 0 < δ) (high : 4*δ ≤ p.ε) :
    Grouping.Angle N (S.X i-S.Q i x) ((S.L x).inUnits (S.Q i x) 1) δ (S.r i) p.ε := by
  let Y := S.inUnits (S.Q i x) one_pos
  have r : 0 < Y.r i := Y.positive_r i mi
  have eq : ‖(Y.L x).residual (Y.X i)-Y.r i • N‖ = Y.r i*δ := by
    rw [Site.normal_offset _ _ _ r,turn]
    change Y.r i*dist (normal (S.inUnits (S.Q i x) one_pos) i x) N = _
    rw [Guard.normal_shift]
  have same : Y.r i = S.r i := div_one _
  have xx : Y.X i = S.X i-S.Q i x := by
    change Site.moved (S.Q i x) 1 (S.X i) = _
    rw [Site.moved,inv_one,one_smul]
  rw [← same,← xx]
  change Grouping.Angle N (Y.X i) (Y.L x) δ (Y.r i) p.ε
  refine Grouping.angle unit r low (by linarith only [high,p.tiny]) p.pos
    (by linarith only [p.tiny]) ((Y.s.mark _ mi).radius _ mx) ?_ ?_ ?_
  · linarith only [eq,mul_pos r low]
  · linarith only [eq,mul_pos r low]
  change ‖(S.inUnits (S.Q i x) one_pos).Q i x‖ ≤ _
  rw [Sample.shift,dist_self]
  exact div_nonneg (mul_pos p.pos (mul_pos r low)).le (by norm_num)

theorem witness (unit : ‖N‖ = 1) (a : S.Hit i x y) (V : Finset S.label)
    (roles : ∀ z ∈ V, S.color z = S.color x ∨ S.color z = S.color y)
    (turn : δ = dist (normal S i x) N) (low : 0 < δ) (high : 4*δ ≤ p.ε)
    (foot : S.d i ≤ p.ε*(S.r i*δ/4))
    (near : ∀ z ∈ V, ‖(S.L z).residual (S.Q i x)‖ ≤ p.ε*(S.r i*δ/4))
    (start : A ≤ δ/8) (stop : 4*δ ≤ B) :
    Axial.InStep V S.L N x y p.ε A B := by
  have v := angle unit a.mem a.left turn low high
  have u := mul_le_mul_of_nonneg_left v.wide p.pos.le
  refine ⟨S.X i,S.Q i x,⟨(half_pos (S.positive_r _ a.mem)).trans_le v.low,
    (div_pos low (by norm_num)).trans_le v.lower,v.upper.trans high,?_,
    fun _ m => (near _ m).trans u,a.tie.symm,fun _ m => a.strict (roles _ m)⟩,
    start.trans v.lower,v.upper.trans stop⟩
  intro z m
  exact ((S.s.mark _ a.mem).spread _ (a.mem_of m) _ a.left).trans (foot.trans u)

theorem directions (S : Sample R3) (V : Finset S.label) : Axial.Directions V S.L := by
  intro i j _ _ ne
  obtain ⟨a,b⟩ := S.skew.angle i j ne
  constructor
  · intro h
    rw [h,real_inner_self_eq_norm_sq,(S.L j).unit] at b
    norm_num at b
  intro h
  rw [h,inner_neg_left,real_inner_self_eq_norm_sq,(S.L j).unit] at a
  norm_num at a

end
end Voronoi.Azimuth
