import Voronoi.Exponent.Transfer

/-!
# Diameters bounded above by a multiple of the rank scale

At these marks the near foot gives a common height bound. The
direction and all gradients can be coded directly in one chart.
-/

namespace Voronoi.Exponent.NearFoot

open Set Finset Count Height Nearest
open scoped Classical

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {N M X Y : E} {i j : Finset S.label} {x y : S.label}
variable {α β K H C d r δ η ε θ γ μ : ℝ} {q n b : ℕ}

variable {o : Finset S.label} {u : Node S N} {κ ζ : ℝ} {A : Annuli n κ}
variable {F : S.label → S.label → Prop} {D l m L : ℕ} {a c : Fin (S.k+2)}

open Local

variable {s : Scale E} {J R : ℝ} {v w : S.label}

namespace Row

variable (g : Row u η d i x y) (t : Prepared S N α θ o)
include g t

theorem near (pd : 0 < d) (p : 0 < η) (tiny : 1000*α*R ≤ η) (cap : S.d i ≤ R*d) :
    ∃ x ∈ i, ‖S.Q i x‖ ≤ η*d/10 ∧ z N (S.Q i x) ≤ (η*d/10)^2/100 := by
  obtain ⟨x,hx,b⟩ := t.near i g.mem
  have v : α*S.d i ≤ η*d/1000 := by
    linarith only [mul_le_mul_of_nonneg_left cap t.pos.le,mul_le_mul_of_nonneg_right tiny pd.le]
  refine ⟨x,hx,by linarith only [v,b,mul_pos p pd],?_⟩
  linarith only [(abs_le.mp (t.near_alt g.mem hx b)).2,
    pow_le_pow_left₀ (mul_pos t.pos (S.positive_d i g.mem)).le v 2,sq_nonneg (η*d)]

theorem bounded_lip (pd : 0 < d) (p : 0 < η) (tiny : 1000*α*R ≤ η) (cap : S.d i ≤ R*d)
    (f : Row u η d j v w) (cap' : S.d j ≤ R*d) :
    |S.Z N j-S.Z N i| * d ≤ (1500/η)*‖S.W N j-S.W N i‖ := by
  have z := t.spread g.mem f.mem g.lower f.lower
    (g.near t pd p tiny cap) (f.near t pd p tiny cap')
  rw [div_mul_eq_mul_div,le_div_iff₀ p]
  linarith only [z]

theorem thin (p : 0 < η) (pd : 0 < d) (sz : S.d i ≤ R*d)
    (cap : θ ≤ 1/8) (big : 10 ≤ C) (cond : 10/η ≤ C)
    (tilt : 8*R ≤ C) (height : 5*R^2 ≤ C) (ne : s.N = N) (eq : s.D = d) :
    Thin S s C 0 i := by
  have low := t.height i g.mem
  have bound : 2*R ≤ C := by linarith only [big,tilt]
  refine ⟨g.mem,by linarith only [big],?_,?_,?_,?_,?_,?_,?_⟩
  · rw [eq]
    apply (mul_le_mul_iff_right₀ p).mp
    linarith only [g.lower,mul_le_mul_of_nonneg_right ((div_le_iff₀ p).mp cond)
      (S.positive_d i g.mem).le]
  · rw [ne,eq]
    linarith only [g.hor,mul_le_mul_of_nonneg_right big pd.le,pd]
  · rw [ne]
    linarith only [t.alt_cap g.mem,big]
  · intro x hx
    rw [eq]
    linarith only [t.foot g.mem hx,sz,mul_le_mul_of_nonneg_right bound pd.le]
  · intro x hx
    rw [ne,eq,sub_zero]
    linarith only [t.altitude g.mem hx,pow_le_pow_left₀ (S.positive_d i g.mem).le sz 2,
      mul_le_mul_of_nonneg_right height (sq_nonneg d)]
  · intro x hx
    rw [eq,ne]
    have b := t.size_cap g.mem hx
    unfold size at b
    linarith only [b,norm_nonneg (S.L x).p,sz,mul_le_mul_of_nonneg_right tilt pd.le]
  · intro x hx
    rw [ne]
    have z := (le_abs_self _).trans ((z_bound t.unit _).trans (t.foot g.mem hx))
    refine le_trans ?_ (le_abs_self _)
    linarith only [z,low.1,t.diam i g.mem,cap,
      one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10) big]

end Row

theorem bounded_rows (p : 0 < η) (tiny : 1000*α*R ≤ η)
    (cap : θ ≤ 1/8) (small : 240*θ ≤ η)
    (big : 10 ≤ C) (cond : 10/η ≤ C) (tilt : 8*R ≤ C) (height : 5*R^2 ≤ C)
    (rule : ChartRule E q n l (4*C) J χ) (wide : 2 ≤ K)
    (gap : 2*(6+3000/η)*J ≤ K) :
    RangeRule E q (n+1) l η α θ K (fun d r => r ≤ R*d) χ := by
  refine ⟨?_⟩
  intro S N o u κ A F d t g pd w
  by_cases live : ∃ x y, F x y
  case neg => exact Sparse.empty fun x y h => live ⟨x,y,h⟩
  obtain ⟨x,y,h⟩ := live
  obtain ⟨i,a,b,z⟩ := w h 0
  let s : Scale E := ⟨N,t.unit,d,pd,(a.small t p small).trans (by norm_num)⟩
  have bounds {x y i} (v : Row u η d i x y) (sd : S.d i ≤ R*d) :
      ContactBounds S s ((0/s.D^2) • N) (4*C) i :=
    (v.thin t p pd sd cap big cond tilt height (s:=s) rfl rfl).contacts
  have large : 4 ≤ 6+3000/η := by linarith only [show 0 < 3000/η by positivity]
  refine rule.apply (bounds a b).query (transfer A pd large rule.pos (gap.trans g))
    (s:=s) (B:=(0/s.D^2) • N) ?_
  intro v r m k
  obtain ⟨j,f,c,l⟩ := w m k.succ
  refine ⟨j,f.hit,bounds f c,?_⟩
  have lip := a.bounded_lip t pd p tiny b f c
  exact transported s rfl (wide.trans g) z.2 l lip (by positivity)
    (show 2*(1+1500/η) ≤ 6+3000/η by rw [div_eq_mul_inv,div_eq_mul_inv]; linarith)

end Voronoi.Exponent.NearFoot
