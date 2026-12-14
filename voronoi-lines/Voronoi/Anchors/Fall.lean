import Voronoi.Anchors.Barrier

/-!
# In one diameter band, growing angles force falling heights
-/

namespace Voronoi.Anchors

open Finset Exponent Exponent.Count Nearest Budget Orders Short Polar
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {k m b n D r q l : ℕ} {K R H c C δ M ε s η : ℝ} {N : R3}
variable {L B : ℝ} {a : Finset S.label → ℝ}

theorem falling (p : 0 < c) (big : 201 ≤ C) (a₀ : Away S N c) (A : Axis S N C)
    (hi : i ∈ S.M) (hj : j ∈ S.M) (band : S.d j ≤ 2*S.d i)
    (gap : 2*C*R/c*β S N i < β S N j) :
    R*S.Z N j < S.Z N i := by
  have e : 2*C*R*β S N i < c*β S N j := by
    rw [div_mul_eq_mul_div,div_lt_iff₀' p] at gap
    exact gap
  have pc : 0 < C := by linarith only [big]
  have z := A.alt hj
  apply lt_of_mul_lt_mul_left _ (mul_pos (mul_pos (show (0:ℝ) < 2 by norm_num) pc)
    (a₀.view p A hi)).le
  have u := (A.horizontal hj).trans (mul_le_mul_of_nonneg_left band pc.le)
  have l := a₀ i hi
  rw [← wsize z] at u
  rw [← wsize (A.alt hi)] at l
  linarith only [mul_lt_mul_of_pos_right e z,
    mul_le_mul_of_nonneg_left u p.le,mul_le_mul_of_nonneg_left l pc.le]

theorem reverse_series (p : 0 < c) (big : 201 ≤ C) (a₀ : Away S N c) (A : Axis S N C)
    {r : ℝ} (pr : 0 < r) (band : ∀ i ∈ S.M, S.d i ∈ Set.Icc r (2*r))
    (B : Series S (β S N) n (2*C*R/c)) :
    ∃ D : Series (S.scaled pr) ((S.scaled pr).Z N) n R,
      ∀ ⦃x y⦄, B.record x y → D.record x y := by
  refine ⟨⟨fun t => B.part t.rev,fun _ => B.sub _,fun _ => B.full _,?_⟩,?_⟩
  case refine_2 =>
    intro x y g t
    obtain ⟨i,hi,z⟩ := g t.rev
    exact ⟨i,hi,z.mem,z.left,z.right,z.ne⟩
  intro t u lt j hj i hi
  have m := B.sub _ hi
  have k := B.sub _ hj
  have gap := B.gaps (Fin.rev_lt_rev.mpr lt) i hi j hj
  rw [Sample.scaled_Z,Sample.scaled_Z,← mul_div_assoc]
  exact (div_lt_div_iff_of_pos_right pr).mpr
    (falling p big a₀ A m k (by linarith only [(band i m).1,(band j k).2]) gap)

structure Stretch (c C H η K : ℝ) (N : R3) (S : Sample R3 χ) : Prop where
  sm : SmallDiameter H S
  axis : Axis S N C
  away : Away S N c
  bounded : ∀ i ∈ S.M, ∀ j ∈ S.M, ‖S.T N j - S.T N i‖ ≤ η →
    K*β S N i < β S N j → S.d j ≤ K*S.d i

theorem Stretch.sub (w : Stretch c C H η K N S) {U} (h : U ⊆ S.M) :
    Stretch c C H η K N (S.within U h) :=
  ⟨w.sm.sub h,w.axis.sub h,w.away.sub h,fun _ hi _ hj => w.bounded _ (h hi) _ (h hj)⟩

end
end Voronoi.Anchors
