import Voronoi.Exponent.WideMotion

/-!
# The local close test when the distant supporter is outside the graph
-/

namespace Voronoi.Exponent.NearFoot

open Set Finset Count Height Nearest
open scoped Classical

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {N M X Y : E} {i j : Finset S.label} {x y : S.label}
variable {α β K H C d r δ η ε θ γ μ : ℝ} {q n : ℕ}

variable {o : Finset S.label} {u : Node S N} {κ ζ : ℝ} {A : Annuli n κ}
variable {F : S.label → S.label → Prop} {D l m L : ℕ} {a c : Fin (S.k+2)}

open Local
variable {s : Scale E} {J R B : ℝ} {v w : S.label} {T : E}

variable {G : TestGraph S q} {U : Annuli (n+1) κ}

structure WideRows (u : Node S N) (A : Annuli n κ) (G : TestGraph S q)
    (η d R ε : ℝ) where
  pick : Fin n → G.edge → Finset S.label
  row : ∀ k e, Row u η d (pick k e) (G.x e) (G.y e)
  large : ∀ k e, R*d ≤ S.d (pick k e)
  dist : ∀ k e, u.radius (pick k e) ∈ Icc (A.lo k) (A.hi k)
  common : ∀ k e j f, ‖u.ray (pick k e)-u.ray (pick j f)‖ ≤ ε/4

namespace WideRows

variable (b : WideRows u U G η d R ε) (e : G.edge) (f : Wide ε B R) (gap : 64 ≤ ε^2*κ)
variable (t : Prepared S N α θ o) (ne : s.N = N) (eq : s.D = B*d) (pd : 0 < d)
include b e f t ne eq pd

theorem measured (gap : 64 ≤ ε^2*κ) (p : 0 < κ/8) (l : 2*4*(κ/8) ≤ κ)
    (k : Fin n) (j : G.edge) :
    ∃ r ∈ Icc ((transfer U s.pos (le_refl 4) p l).lo k) ((transfer U s.pos (le_refl 4) p l).hi k),
      Along (S.Y s (b.pick 0 e)) (u.ray (b.pick 0 e)) (S.Y s (b.pick k.succ j)) r ε := by
  let i := b.pick k.succ j
  have d := b.dist k.succ j
  have pj := (U.lo_pos _).trans_le d.1
  have sep : κ*u.radius (b.pick 0 e) ≤ u.radius i :=
    (mul_le_mul_of_nonneg_left (b.dist 0 e).2
      (by linarith only [p])).trans ((U.gaps (Fin.succ_pos k)).trans d.1)
  refine ⟨u.radius i/s.D,?_,f.outer gap t ne eq pd
    (b.row 0 e) (b.large _ _) (b.row k.succ j) (b.large _ _) pj sep (b.common _ _ _ _)⟩
  exact ⟨div_le_div_of_nonneg_right ((half_le_self (U.lo_pos k.succ).le).trans d.1) s.pos.le,
    div_le_div_of_nonneg_right (d.2.trans (by linarith only [U.hi_pos k.succ])) s.pos.le⟩

theorem entry (tiny : d ≤ 1/24) (k) :
    ‖s.v (S.L (G.label k))‖ ≤ 4 ∧ Aligned N (s.A (S.L (G.label k)) (S.Y s (b.pick 0 e))) 4 ε := by
  rcases k with i|j
  · obtain ⟨z,rfl⟩ := G.usedL i
    exact f.aligned t (b.row 0 e) ne eq pd tiny (b.row 0 z).first (b.row 0 z).left
  · obtain ⟨z,rfl⟩ := G.usedR j
    exact f.aligned t (b.row 0 e) ne eq pd tiny (b.row 0 z).second (b.row 0 z).right

end WideRows

namespace WideRows
variable {S : Sample E} {G : TestGraph S q} {o : Finset S.label} {u : Node S N}
variable (b : WideRows u U G η d R ε) (e : G.edge) (f : Wide ε B R) (gap : 64 ≤ ε^2*κ)
variable (t : Prepared S N α θ o) (ne : s.N = N) (eq : s.D = B*d) (pd : 0 < d)
include b e f t ne eq pd

theorem annular (gap : 64 ≤ ε^2*κ) (p : 0 < κ/8) (l : 2*4*(κ/8) ≤ κ) :
    Annular s G (S.Y s (b.pick 0 e)) (u.ray (b.pick 0 e)) ε
      (transfer U s.pos (le_refl 4) p l) := by
  constructor
  · intro j
    exact ⟨_,f.inner t ne eq pd (b.row 0 e) (b.large _ _) (b.dist _ _).2
      (b.row 0 j) (b.large _ _) (b.dist _ _).2,Sample.chart_win s G (b.row 0 j).hit⟩
  · intro k j
    obtain ⟨r,h,a⟩ := b.measured e f t ne eq pd gap p l k j
    exact ⟨r,h,_,a,Sample.chart_win s G (b.row k.succ j).hit⟩

theorem site (tiny : d ≤ 1/24) (k) :
    ‖s.v (G.sites k)‖ ≤ 4 ∧ Aligned N (s.A (G.sites k) (S.Y s (b.pick 0 e))) 4 ε := by
  cases k with
  | inl i => exact b.entry e f t ne eq pd tiny (.inl i)
  | inr j => exact b.entry e f t ne eq pd tiny (.inr j)

theorem order (gap : 64 ≤ ε^2*κ) (tiny : d ≤ 1/24) (endpt : ∀ k, κ*U.hi k ≤ d)
    (seed : Frame E) (test : CloseTest E q n 4 1 ε) : G.Ordered := by
  have pk : 0 < κ := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) gap) (sq_nonneg _)
  have p : 0 < κ/8 := by positivity
  have l : 2*4*(κ/8) ≤ κ := by linarith
  have a := b.annular e f t ne eq pd gap p l
  have size : d ≤ s.D := by rw [eq]; linarith only [mul_le_mul_of_nonneg_right f.big pd.le]
  have fine := f.fine gap size endpt p l
  let T := u.ray (b.pick 0 e)
  have unit : ‖T‖ = 1 := Node.ray_unit ((U.lo_pos _).trans_le (b.dist 0 e).1)
  obtain ⟨g,gn,gt,_⟩ := seed.with_axes t.unit unit (u.ray_flat t.unit _) 0
  have dir : Transverse g T 1 0 :=
    ⟨by rw [one_smul,zero_smul,add_zero]; exact gt.symm,one_pos,le_rfl,by norm_num⟩
  refine test.order a fine dir unit (by norm_num) ?_
    (fun k => (b.site e f t ne eq pd tiny k).1) ?_
  · rw [Scale.P,Scale.axis_apply,ne,← gn,g.Ne,mul_zero,zero_smul,add_zero,g.norme]
  · rw [gn]
    exact fun k => (b.site e f t ne eq pd tiny k).2

end WideRows
end Voronoi.Exponent.NearFoot
