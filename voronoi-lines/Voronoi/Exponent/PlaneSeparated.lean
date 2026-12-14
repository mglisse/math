import Voronoi.Exponent.PlaneSmall

/-!
# Large labels in widely separated bands

The two signs of the axial displacement come from interchanging
the roles of an inner anchor and an actual outer mark. At any
selected slice the transverse order is then forced.
-/

namespace Voronoi.Exponent.NearFoot

open Set Finset Count Height Nearest Local
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {N X Y T O : E} {i j o : Finset S.label} {x y : S.label}
variable {α θ η κ ζ δ ρ ξ d t ω τ ε K : ℝ} {q n m l D : ℕ}
variable {u : Node S N} {G : TestGraph S q} {A : Annuli n κ}
variable {s : Scale E} {f g : Frame E}

namespace Batch

variable {a : Batch G u A d ρ ζ} {l₁ l₂ : G.J}
variable (p : Prepared S N α θ o) (cap : θ ≤ 1/100000)

namespace Rays

variable (b : Accuracy ξ ω τ ρ ζ) (r : a.Rays g ω) (gap : 16 ≤ ω*κ)
include b r gap

theorem near (k : Fin n) (e j : G.edge) :
    ‖h N (S.X (a.pick k e)-S.X (a.start j))-u.radius (a.pick k e) • g.T‖ ≤
    u.radius (a.pick k e)/8 := by
  let i := a.pick k e
  have p := (A.lo_pos k).trans_le (a.dist k e).1
  have le : ‖h N (S.X (a.start j))-u.O‖ ≤ ω/16*u.radius i :=
    (a.inside j).trans ((a.core_small gap b.pw k).trans
      (mul_le_mul_of_nonneg_left (a.dist k e).1 (by linarith only [b.pw])))
  have f : ‖h N (S.X i)-u.O-u.radius i • g.T‖ ≤ ω/16*u.radius i := r.horizontal k e
  rw [map_sub,← sub_sub_sub_cancel_right (h N (S.X (a.pick k e))) (h N (S.X (a.start j))) u.O,
    sub_right_comm]
  refine (norm_sub_le _ _).trans ((add_le_add f le).trans ?_)
  linarith only [p,mul_le_mul_of_nonneg_right b.omega p.le]

include p

theorem transverse (k : Fin n)
    (tiny : 8*(a.error l₁+a.error l₂) ≤ ‖a.L l₁-a.L l₂‖) :
    ‖a.L l₁-a.L l₂‖/2 ≤ |inner ℝ g.e (a.L l₁-a.L l₂)| := by
  have x := a.compare p (a.anchor_win p l₁) (a.allowed p (a.later k (a.edge l₂)))
  have y := a.compare p (a.allowed p (a.later k (a.edge l₁))) (a.anchor_win p l₂)
  rw [a.second,a.second] at x y
  have orth : inner ℝ (a.L l₁-a.L l₂) g.N = 0 := by
    rw [r.axis,real_inner_comm,← alt,map_sub,a.slope_flat p,a.slope_flat p,sub_zero]
  refine large_transverse g orth tiny x y ((A.lo_pos k).trans_le (a.dist k (a.edge l₂)).1)
    ((A.lo_pos k).trans_le (a.dist k (a.edge l₁)).1) (r.near b gap k _ _) ?_
  rw [← neg_sub _ (S.X (a.anchor l₂)),map_neg,smul_neg,neg_sub_neg,norm_sub_rev]
  exact r.near b gap k _ _

include cap

theorem ordered (far : 10000000*a.scale l₁ ≤ a.scale l₂) (k) :
    a.Order g ω G.m l₁ l₂ k := by
  intro ne c
  obtain ⟨dist,tiny⟩ := a.separated p cap far
  refine Height.wide dist tiny (r.transverse p b gap k tiny) ?_
  intro e _ m j _ h
  have f := a.compare p (c.win e) (c.win j)
  rw [m,h,c.across] at f
  refine ⟨?_,_,f⟩
  intro eq
  exact ne (m.symm.trans ((congrArg G.m (c.injective p eq)).trans h))

end Rays

end Batch
end Voronoi.Exponent.NearFoot
