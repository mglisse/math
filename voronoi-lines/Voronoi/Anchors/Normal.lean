import Voronoi.Anchors.Survive

/-!
# The single-band test in the old angle order
-/

namespace Voronoi.Anchors

open Finset Exponent Exponent.Count Nearest Budget Orders Short Polar
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {k m b n D r q l : ℕ} {K R H c C δ M ε s η : ℝ} {N : R3}
variable {L B α θ κ : ℝ} {M' O : R3} {a : Finset S.label → ℝ}

open NearFoot

theorem Tiny.grow (t : Tiny ε S) (cut : ε ≤ c) : Tiny c S := by
  intro i hi
  obtain ⟨x,hx,f⟩ := t i hi
  exact ⟨x,hx,fun j hj => (f j hj).trans (mul_le_mul_of_nonneg_right cut (S.positive_d j hj).le)⟩

theorem prepare_view (a : Initial S N c θ) (tiny : Tiny (1/100) S)
    (pc : 0 < c) (low : c ≤ 1/10000) (cap : θ ≤ 1)
    (pa : 0 < α) (cut : α ≤ 1/100) (cost : 64*c ≤ α) (ne : S.M.Nonempty) :
    ∃ O M' j, Turn N M' S ∧ Prepared (S.inUnits O one_pos) M' α θ j := by
  have sm : c ≤ 1/1000 := by linarith only [low]
  obtain ⟨O,j,s⟩ := a.anchor_at pc sm cap ne
  obtain ⟨M',g,u⟩ := s.tilt pc sm cap Frame.euclidean pa cut cost
  have tilt (i) (hi : i ∈ S.M) : ‖M'-N‖ ≤ S.d i/1000 := by
    have e : ‖M'-N‖ ≤ 7*(c*(S.d i/1)) := g i hi
    rw [div_one] at e
    linarith only [e,mul_le_mul_of_nonneg_right low (S.positive_d i hi).le,S.positive_d i hi]
  have z : ‖M'-N‖ ≤ 1/100 := by
    have m : j ∈ S.M := s.mem
    linarith only [tilt j m,a.diam j m,cap]
  exact ⟨O,M',j,⟨a.unit,u.unit,z,tilt,a.height,tiny⟩,u⟩

theorem prepared (v : Turn N M' S) (O : R3) (p : Positive N S)
    (test : ∀ j, ∀ w : Annuli b κ,
      Sparse univ (w.record (occurrences S.M) ((S.inUnits O one_pos).W M') j) q l)
    (A : Series S (β S N) (b+1+1) (max 16 (6*κ))) :
    Sparse univ A.record q l := by
  obtain ⟨j,w,t⟩ := v.survive O κ p A
  refine (test j w).reorder ?_
  intro x y g
  obtain ⟨_,_,u⟩ := g 0
  rcases lt_or_gt_of_ne u.ne with h|h
  · exact .inl (t h g)
  refine .inr (t h ?_)
  intro r
  obtain ⟨i,hi,z⟩ := g r
  exact ⟨i,hi,z.symm⟩

end
end Voronoi.Anchors
