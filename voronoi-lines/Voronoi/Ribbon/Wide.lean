import Voronoi.Ribbon.Partition
import Voronoi.Ribbon.Stack

/-!
# An exceptional pair can miss only one step of the outer test
-/

namespace Voronoi.Ribbon

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {z : Finset S.label → R3} {g : Finset S.label → Finset S.label}
variable {f : ℕ → ℕ} {w : Finset S.label → ℝ}

structure Wide (S : Sample R3) (N : R3) (c θ : ℝ) (w : Finset S.label → ℝ) : Prop where
  pt : 0 < θ
  unit : ‖N‖ = 1
  pc : 0 < c
  cap : c ≤ 1
  dir : ∀ i ∈ S.M, ∀ x ∈ i, ‖(S.L x).u-N‖ ≤ θ/2
  narrow : ∀ i ∈ S.M, 1000000*S.d i ≤ c*w i
  lower : ∀ i ∈ S.M, ∃ x y, S.Hit i x y ∧
    100*c*w i ≤ dist (stretch N θ (S.Q i x)) (stretch N θ (S.Q i y))
  exceptional : ∀ ⦃i j x y⦄, S.Hit i x y → S.Hit j x y →
    dist (stretch N θ (S.Q i x)) (stretch N θ (S.Q i y)) < 100*c*w i →
    dist (stretch N θ (S.Q j x)) (stretch N θ (S.Q j y)) < 100*c*w j →
    c*w i ≤ w j
  upper : ∀ i ∈ S.M, ∀ x ∈ i, ∀ y ∈ i,
    dist (stretch N θ (S.Q i x)) (stretch N θ (S.Q i y)) ≤ w i

namespace Wide
variable (p : Wide S N c θ w)
include p

theorem sub (s : I ⊆ S.M) : Wide (S.within I s) N c θ w :=
  ⟨p.pt,p.unit,p.pc,p.cap,fun _ m => p.dir _ (s m),fun _ m => p.narrow _ (s m),
    by
      intro i m
      obtain ⟨x,y,t,a⟩ := p.lower _ (s m)
      exact ⟨x,y,⟨m,t.left,t.right,t.ne⟩,a⟩,
    fun _ _ _ _ a b => p.exceptional ⟨s a.mem,a.left,a.right,a.ne⟩
      ⟨s b.mem,b.left,b.right,b.ne⟩,fun _ m => p.upper _ (s m)⟩

theorem shift (O : R3) : Wide (S.inUnits O one_pos) N c θ w := by
  refine ⟨p.pt,p.unit,p.pc,p.cap,p.dir,?_,?_,?_,?_⟩
  · intro j m
    change 1000000*(S.d j/1) ≤ _
    rw [div_one]
    exact p.narrow _ m
  · intro j m
    obtain ⟨x,y,t,a⟩ := p.lower j m
    refine ⟨x,y,⟨m,t.left,t.right,t.ne⟩,?_⟩
    rw [measure_shift p.pt]
    exact a
  · intro i j x y a b
    rw [measure_shift p.pt,measure_shift p.pt]
    exact p.exceptional ⟨a.mem,a.left,a.right,a.ne⟩ ⟨b.mem,b.left,b.right,b.ne⟩
  intro j hj x hx y hy
  rw [measure_shift p.pt]
  exact p.upper _ hj _ hx _ hy

theorem pos (m : i ∈ S.M) : 0 < w i :=
  pos_of_mul_pos_right ((mul_pos (by norm_num) (S.positive_d _ m)).trans_le
    (p.narrow _ m)) p.pc.le

theorem close (m : i ∈ S.M) (l : x ∈ i) : ‖(S.L x).u-N‖ ≤ θ := by
  linarith only [p.dir _ m _ l,p.pt]

theorem gauge : Gauge S (stretch N θ) w :=
  ⟨fun _ h => p.pos h,expanded p.pt,
    fun _ hi _ _ x hx _ => station_step (S.L x) p.pt p.unit (p.close hi hx) _ _,p.upper⟩

theorem moving (V : Motion) (q : ℕ) (g : 20100 ≤ c*K)
    (bound : ∀ i ∈ S.M, ∀ x ∈ i, dist (stretch N θ (S.Q i x)) (stretch N θ 0) ≤ 201*w i)
    (A : Series S w (2*V.need+1) K) :
    Sparse univ A.record q (V.price V.need (levels S.n)) := by
  obtain ⟨a,b,pa,ab,sep,fit⟩ := A.bounds p.gauge.positive
  let f := fun t : Fin V.need => (⟨2*t.val+1,by omega⟩ : Fin (2*V.need+1))
  let l := fun t : Fin V.need => (⟨2*t.val+2,by omega⟩ : Fin (2*V.need+1))
  have before (t) : f t < l t := by simp [Fin.lt_def,f,l]
  have pk : 1 ≤ K := by
    have d : 0 < K := pos_of_mul_pos_right (by linarith only [g] : 0 < c*K) p.pc.le
    linarith only [g,mul_le_mul_of_nonneg_right p.cap d.le]
  have order (t u) (e : t ≤ u) : a t ≤ a u ∧ b t ≤ b u := by
    rcases eq_or_lt_of_le e with e|e
    · subst u; exact ⟨le_rfl,le_rfl⟩
    have d := (pa t).trans_le (ab _)
    constructor <;> linarith only [sep e,ab t,ab u,mul_le_mul_of_nonneg_right pk d.le]
  refine V.cover q (a:=fun t => c*a (f t)) (z:=fun t => 201*b (l t)) le_rfl
    (fun t => (mul_pos p.pc (pa _)).le) ?_ ?_ ?_
  · intro t
    linarith only [mul_le_mul_of_nonneg_right p.cap (pa (f t)).le,pa (f t),
      ab (f t),(order _ _ (before t).le).2]
  · intro t u e
    have lt : l t < f u := by simp only [Fin.lt_def,l,f]; omega
    have d := (pa (l t)).trans_le (ab _)
    linarith only [mul_lt_mul_of_pos_left (sep lt) p.pc,mul_le_mul_of_nonneg_right g d.le]
  intro x y g₀ t
  have pick : ∃ v, f t ≤ v ∧ v ≤ l t ∧ ∃ i ∈ A.part v, S.Hit i x y ∧
      100*c*w i ≤ dist (stretch N θ (S.Q i x)) (stretch N θ (S.Q i y)) := by
    obtain ⟨i,m,e⟩ := g₀ (f t)
    obtain ⟨j,r,h⟩ := g₀ (l t)
    by_cases b : 100*c*w i ≤ dist (stretch N θ (S.Q i x)) (stretch N θ (S.Q i y))
    · exact ⟨_,le_rfl,(before t).le,i,m,e,b⟩
    refine ⟨_,(before t).le,le_rfl,j,r,h,le_of_not_gt fun a => ?_⟩
    linarith only [p.exceptional h e a (lt_of_not_ge b),p.pos e.mem,
      mul_lt_mul_of_pos_left (A.gaps (before t) _ m _ r) p.pc,
      mul_le_mul_of_nonneg_right g (p.pos e.mem).le]
  obtain ⟨v,left,right,i,m,e,wide⟩ := pick
  have start : 0 < v := lt_of_lt_of_le (by simp [Fin.lt_def,f]) left
  obtain ⟨j,l₀,f₀⟩ := g₀ 0
  have off (u) (r : u ∈ j) : ‖(S.L u).p‖ ≤ c*θ*w i := by
    have v := near_offset p.pt p.unit (S.L u) (p.close f₀.mem r) (S.X j) (bound _ f₀.mem _ r)
    linarith only [v,mul_le_mul_of_nonneg_right g (mul_pos p.pt (p.pos f₀.mem)).le,
      mul_lt_mul_of_pos_left (A.gaps start _ l₀ _ m) (mul_pos p.pc p.pt),
      mul_pos p.pt (p.pos f₀.mem)]
  have sum : 90*c*w i ≤ ‖S.Q i x‖+‖S.Q i y‖ := by
    have r := stretched_chord (S.L x) (S.L y) p.pt p.unit (S.X i)
      (p.close e.mem e.left) (p.close e.mem e.right)
    change θ*dist (stretch N θ (S.Q i x)) (stretch N θ (S.Q i y)) ≤
      ‖(S.L x).p-(S.L y).p‖+θ*(‖S.Q i x‖+‖S.Q i y‖) at r
    apply le_of_mul_le_mul_left _ p.pt
    linarith only [r,off x f₀.left,off y f₀.right,norm_sub_le (S.L x).p (S.L y).p,
      mul_le_mul_of_nonneg_left wide p.pt.le,mul_pos (mul_pos p.pc p.pt) (p.pos e.mem)]
  refine ⟨i,e,?_⟩
  intro u hu
  have large : c*w i ≤ ‖S.Q i u‖ := by
    rcases hu with rfl|rfl <;> linarith only [sum,width_of e,width_of e.symm,p.narrow _ e.mem,
      S.positive_d _ e.mem]
  refine ⟨(mul_le_mul_of_nonneg_left ((order _ _ left).1.trans (fit _ _ m).1) p.pc.le).trans large,?_⟩
  have a := (expanded p.pt _ _).trans (bound _ e.mem u (e.mem_of hu))
  rw [dist_zero_right] at a
  exact a.trans (mul_le_mul_of_nonneg_left ((fit _ _ m).2.trans (order _ _ right).2) (by norm_num))

theorem tasks (V : Motion) (q : ℕ) (g : 20100 ≤ c*K) :
    Tasks S (stretch N θ) w (fun _ => True) q (2*V.need+1) (V.price V.need) K := by
  refine ⟨p.gauge,?_,fun _ _ _ _ _ _ _ _ => represents trivial⟩
  intro i _ x _ F m fit A
  refine ((p.shift (S.Q i x)).sub m).moving V q g ?_ A
  intro j hj y hy
  change dist (stretch N θ ((S.inUnits (S.Q i x) one_pos).Q j y)) (stretch N θ 0) ≤ _
  rw [origin p.pt]
  exact fit _ hj _ hy

end Wide

end
end Voronoi.Ribbon

