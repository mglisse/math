import Voronoi.Stations.Facing

/-!
# What an empty sphere says at the station of its second contact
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

def pos (S : Sample R3 χ) (i : Finset S.label) (y : S.label) :=
  (S.L y).station (S.X i)

theorem station_le (i : Finset S.label) (y : S.label) :
    |pos S i y| ≤ ‖S.Q i y‖ := by
  have v := Local.axis_bound (S.L y).unit (S.Q i y)
  rw [real_inner_comm (S.L y).u] at v
  change |(S.L y).station ((S.L y).atStation _)| ≤ _ at v
  rw [Site.station_at] at v
  exact v

theorem foot_le (i : Finset S.label) (y : S.label) :
    ‖S.Q i y‖ ≤ ‖(S.L y).p‖ + |pos S i y| := by
  exact (norm_add_le (S.L y).p (pos S i y • (S.L y).u)).trans_eq (by
    rw [norm_smul,Real.norm_eq_abs,(S.L y).unit,mul_one])

structure Far (S : Sample R3 χ) (s : ℝ) (i : Finset S.label) (x y : S.label) : Prop where
  hit : S.Hit i x y
  near : ‖S.Q i x‖ ≤ s
  off : ‖(S.L y).p‖ ≤ s
  long : 100*s ≤ |pos S i y|
  away : 0 < |pos S i y|

/-- Intersection at a nonzero common station is impossible in a
dominant comparison. It would force equal directions there. -/
theorem Dominant.positive (p : Dominant (S.L y) (S.L z) T)
    (t : 0 < |T|) (ne : y ≠ z) : 0 < ‖chord (S.L y) (S.L z) T‖ := by
  cases χ with
  | none => exact norm_sub_pos_iff.mpr (S.skew.disjoint _ _ ne.symm _ _)
  | some d =>
    by_contra! h
    have e : (S.L z).atStation T = (S.L y).atStation T :=
      sub_eq_zero.mp (norm_le_zero_iff.mp h)
    have m : (S.L z).u = (S.L y).u := by
      apply sub_eq_zero.mp
      apply norm_le_zero_iff.mp
      apply le_of_mul_le_mul_left _ t
      linarith only [p.large,h]
    have w := S.sites z y ne.symm ((S.L z).atStation T) (by
      conv_rhs => rw [e]
      rw [Site.foot,Site.foot,Site.station_at,Site.station_at,e])
    simp [m,(S.L y).unit] at w

namespace Far

theorem upper (h : Far S s i x y) :
    S.r i*‖normal S i x-normal S i y‖ ≤ 2*|pos S i y| := by
  rw [same_station h.hit.mem]
  linarith only [norm_sub_le (S.Q i y) (S.Q i x),h.near,h.off,h.long,h.away,foot_le (S:=S) i y]

theorem magnitude (h : Far S s i x y) :
    |pos S i y| ≤ 2*S.r i*|inner ℝ (S.L y).u (normal S i x)| ∧
    S.r i*|inner ℝ (S.L y).u (normal S i x)| ≤ 2*|pos S i y| := by
  have g : pos S i y = inner ℝ (S.L y).u (S.Q i x) +
      S.r i*inner ℝ (S.L y).u (normal S i x) := by
    conv_lhs => rw [pos,Site.station,center h.hit.mem x,inner_add_right,real_inner_smul_right]
  have r := S.positive_r _ h.hit.mem
  constructor
  · have a := abs_add_le (inner ℝ (S.L y).u (S.Q i x))
      (S.r i*inner ℝ (S.L y).u (normal S i x))
    rw [← g,abs_mul,abs_of_pos r] at a
    have d := Local.axis_bound (S.L y).unit (S.Q i x)
    rw [real_inner_comm (S.L y).u] at d
    linarith only [a,d,h.near,h.long,h.away]
  have a := Local.axis_bound (S.L y).unit (normal S i x-normal S i y)
  rw [real_inner_comm (S.L y).u,inner_sub_right,normal_orth,sub_zero] at a
  exact (mul_le_mul_of_nonneg_left a r.le).trans h.upper

theorem test (h : Far S s i x y) (z : S.label) (off : ‖(S.L z).p‖ ≤ s)
    (d : ‖(S.L z).u-(S.L y).u‖ ≤ 1/100)
    (w : 10000*|pos S i y| ≤ S.r i*‖normal S i x-N‖) :
    100*inner ℝ (normal S i x) (chord (S.L y) (S.L z) (pos S i y)) ≤
      ‖normal S i x-N‖*‖chord (S.L y) (S.L z) (pos S i y)‖ := by
  let W := chord (S.L y) (S.L z) (pos S i y)
  have f : 2*S.r i*inner ℝ (normal S i y) W ≤ ‖W‖^2 :=
    Aspect.test h.hit.mem h.hit.right z (pos S i y)
  have n : ‖W‖ ≤ |pos S i y| := chord_le h.off off h.long d
  have a := real_inner_le_norm (normal S i x-normal S i y) W
  rw [inner_sub_left] at a
  apply le_of_mul_le_mul_left _ (S.positive_r _ h.hit.mem)
  change S.r i*(100*inner ℝ (normal S i x) W) ≤ S.r i*(‖normal S i x-N‖*‖W‖)
  linarith only [f,mul_le_mul_of_nonneg_right n (norm_nonneg W),
    mul_le_mul_of_nonneg_left a (S.positive_r _ h.hit.mem).le,
    mul_le_mul_of_nonneg_right h.upper (norm_nonneg W),
    mul_le_mul_of_nonneg_right w (norm_nonneg W),mul_nonneg h.away.le (norm_nonneg W)]

theorem opposite (h : Far S s i x y) (g : Caps S b) (near : ‖N-b.T‖ ≤ 1/100000000)
    (m : Along b (normal S i x-N))
    (w : 10000*|pos S i y| ≤ S.r i*‖normal S i x-N‖)
    (ne : y ≠ z) (off : ‖(S.L z).p‖ ≤ s)
    (dir : ‖(S.L z).u-b.N‖ ≤ 1/100000000)
    (p : Dominant (S.L y) (S.L z) (pos S i y))
    (v : 0 ≤ inner ℝ N (chord (S.L y) (S.L z) (pos S i y))) :
    inner ℝ (normal S i x-N) b.e * inner ℝ (chord (S.L y) (S.L z) (pos S i y)) b.e < 0 := by
  have u := g.direction _ h.hit.mem _ h.hit.right
  have d : ‖(S.L z).u-(S.L y).u‖ ≤ 1/100 := by
    linarith only [norm_sub_le_norm_sub_add_norm_sub (S.L z).u b.N (S.L y).u,
      norm_sub_rev b.N (S.L y).u,u,dir]
  exact facing near (g.near _ h.hit.mem _ h.hit.left) m
    (pos_of_mul_pos_right ((mul_pos (by norm_num) h.away).trans_le w)
      (S.positive_r _ h.hit.mem).le)
    (p.positive h.away ne)
    (p.chord_small u off h.long d) v (h.test z off d w)

end Far

end
end Voronoi.Stations
