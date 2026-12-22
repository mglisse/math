import Voronoi.Falling.Signs

/-!
# The third coordinate in a cap of oriented lines and normals
-/

namespace Voronoi.Stations

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}

/-- The first axis of the frame is close to all line directions.
Its second axis is close to all inward unit normals. -/
structure Caps (S : Sample R3 χ) (b : Frame R3) : Prop where
  direction : ∀ i ∈ S.M, ∀ x ∈ i, ‖(S.L x).u-b.N‖ ≤ 1/100000000
  near : ∀ i ∈ S.M, ∀ x ∈ i, ‖normal S i x-b.T‖ ≤ 1/100000000

theorem Caps.flip (g : Caps S b) : Caps S b.flip := ⟨g.direction,g.near⟩

theorem caps (r : Aligned S c) (u : Common S c) (small : 100000000*c ≤ 1) :
    ∃ b, Caps S b := by
  rcases S.M.eq_empty_or_nonempty with e|⟨i,m⟩
  · exact ⟨Frame.euclidean,fun _ h => (notMem_empty _ (e ▸ h)).elim,
      fun _ h => (notMem_empty _ (e ▸ h)).elim⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < i.card by rw [S.s.size i m]; omega)
  obtain ⟨f,N,T,_⟩ := Frame.euclidean.with_axes (S.L x).unit (norm_normal m hx)
    (normal_orth ..) 0
  refine ⟨f,?_,?_⟩
  · intro j mj y hy
    rw [N]
    linarith only [r _ mj _ hy _ m _ hx,small]
  intro j mj y hy
  rw [T]
  linarith only [u _ mj _ hy _ m _ hx,small]

theorem Caps.apart (h : Caps S b) (mi : i ∈ S.M) (mx : x ∈ i) (my : y ∈ i) :
    ‖(S.L x).u-(S.L y).u‖ ≤ 1/10000000 := by
  linarith only [norm_sub_le_norm_sub_add_norm_sub (S.L x).u b.N (S.L y).u,
    norm_sub_rev b.N (S.L y).u,h.direction _ mi _ mx,h.direction _ mi _ my]

def Along (b : Frame R3) (X : R3) :=
  100*(|inner ℝ X b.N|+|inner ℝ X b.T|) ≤ ‖X‖

theorem Along.signed (a : Along b X) :
    99*‖X‖ ≤ 100*|inner ℝ X b.e| := by
  linarith only [show 100*(|inner ℝ X b.N|+|inner ℝ X b.T|) ≤ ‖X‖ from a,b.norm_bound X]

theorem change (d : ‖U-V‖ ≤ c) (X : R3) :
    |inner ℝ X V| ≤ |inner ℝ X U| + c*‖X‖ := by
  rw [real_inner_comm V,real_inner_comm U,
    ← sub_sub_cancel (inner ℝ U X) (inner ℝ V X)]
  refine (abs_sub ..).trans (add_le_add le_rfl ?_)
  rw [← inner_sub_left]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right d (norm_nonneg _))

/-- A difference of unit normals has a small component along the cap axis. -/
theorem second (p : ‖X‖ = 1) (q : ‖Y‖ = 1)
    (u : ‖X-b.T‖ ≤ 1/100000000) (v : ‖Y-b.T‖ ≤ 1/100000000) :
    100000000*|inner ℝ (X-Y) b.T| ≤ ‖X-Y‖ := by
  have a := (abs_real_inner_le_norm (X-Y) (X-b.T)).trans
    (mul_le_mul_of_nonneg_left u (norm_nonneg _))
  have g := (abs_real_inner_le_norm (X-Y) (Y-b.T)).trans
    (mul_le_mul_of_nonneg_left v (norm_nonneg _))
  have l : inner ℝ (X-Y) X + inner ℝ (X-Y) Y = 0 := by
    rw [inner_sub_left,inner_sub_left,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
      p,q,real_inner_comm Y X]
    ring
  rw [inner_sub_right] at a g
  rw [mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ) < 100000000)]
  exact abs_le.mpr ⟨by linarith only [l,(abs_le.mp a).2,(abs_le.mp g).2],
    by linarith only [l,(abs_le.mp a).1,(abs_le.mp g).1]⟩

theorem along (p : ‖X‖ = 1) (q : ‖Y‖ = 1)
    (u : ‖X-b.T‖ ≤ 1/100000000) (v : ‖Y-b.T‖ ≤ 1/100000000)
    (d : ‖U-b.N‖ ≤ 1/100000000)
    (m : 1000*|inner ℝ U (X-Y)| ≤ ‖X-Y‖) : Along b (X-Y) := by
  have a := change d (X-Y)
  rw [real_inner_comm U (X-Y)] at a
  unfold Along
  linarith only [a,m,second p q u v,norm_nonneg (X-Y)]

theorem Along.product (a : Along b X) (Y : R3) :
    100*|inner ℝ X Y - inner ℝ X b.e * inner ℝ Y b.e| ≤ ‖X‖*‖Y‖ := by
  have eq : inner ℝ X Y = inner ℝ X b.N * inner ℝ Y b.N +
      inner ℝ X b.T * inner ℝ Y b.T + inner ℝ X b.e * inner ℝ Y b.e := by
    conv_lhs => rw [b.split X]
    rw [real_inner_comm Y]
    simp only [inner_add_right,real_inner_smul_right]
  rw [eq,add_sub_cancel_right]
  refine (mul_le_mul_of_nonneg_left (abs_add_le ..) (by norm_num : (0:ℝ) ≤ 100)).trans ?_
  rw [abs_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (Local.axis_bound b.normN Y) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (Local.axis_bound b.normT Y) (abs_nonneg _)))
    (by norm_num : (0:ℝ) ≤ 100)).trans (by
      rw [← add_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right a (norm_nonneg _))

end
end Voronoi.Stations
