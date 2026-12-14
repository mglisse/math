import Voronoi.AngularScale.Exclude
import Voronoi.AngularScale.Trial

/-!
# The order at the median satisfies both interval rules
-/

namespace Voronoi.AngularScale

open Finset Exponent Exponent.Count Exponent.Nearest Angular AngularCount
open scoped Classical
noncomputable section

variable {E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m n q B : ℕ} {a b c d i j h l y z : α} {F G : α → α → Prop}
variable {V : Finset α} {left : α → Prop} {L : α → Site E} {f : Frame E}
variable {ε K θ r x t : ℝ} {H X w : α → α → ℝ} {T : Fin m → ℝ}
variable {o W : ℝ} {ω : Fin m → ℝ}

theorem compare (s : Run G f L ε K T n) (clk : Clock G f L T w ω)
    (g : Scale ε K) (t : Fin n ↪o Fin m)
    (cd : G c d) (cb : G c b) (hl : G h l) (ne : d ≠ b) (le : w c d ≤ w c b)
    (rd : Prior (fun k => statistic f L (T k)) G c d)
    (rb : Prior (fun k => statistic f L (T k)) G c b) :
    ∃ k F H X a, Moment F f L ε K (T (t k)) H X w (ω (t k)) ∧ F a b ∧ F c b ∧
      F c d ∧ F h l ∧ statistic f L (T (t k)) a < statistic f L (T (t k)) c ∧
      statistic f L (T (t k)) b < statistic f L (T (t k)) d := by
  obtain ⟨k,F,H,X,ok,sub,p,u,v,alt⟩ := trial s t cb cd hl ne.symm rb rd
  have z := clk.read g (t k) ok sub
  rcases alt with ⟨l,a,e,y⟩|⟨l,a,e,y⟩
  · exact ⟨k,F,H,X,a,z,e,p,u,v,y,l⟩
  · exfalso
    linarith only [z.separation e u p y l,z.later u,le,z.mass p]

variable [Fintype α] [DecidableEq α]

theorem on_list (s : Run G f L ε K T n) (clk : Clock G f L T w ω)
    (g : Scale ε K) (many : 2*n+1 ≤ m)
    (lr : ∀ ⦃x y⦄, G x y → left x ∧ ¬left y)
    (sub : ∀ ⦃i j⦄, F i j → G i j)
    (prior : ∀ ⦃i j⦄, F i j → Prior (fun k => statistic f L (T k)) G i j) :
    Sparse univ F q 16 := by
  let k := Reach.middle many
  obtain ⟨r,inj,lt,ord⟩ := AngularCount.order left (statistic f L (T k))
  refine AngularCount.sparse (p:=fun i => ‖(L i).p‖) (r:=r) (w:=w) (J:=10000) ?_
    (fun _ _ e => lr (sub e))
  refine ⟨by norm_num,inj,?_,?_,?_,?_,?_⟩
  · intro c b e
    exact lt (lr (sub e)).1 (lr (sub e)).2 (s.orient k (sub e))
  · intro c b e
    linarith only [clk.far (sub e),norm_nonneg (L c).p]
  · intro c b e
    exact ⟨(norm_nonneg _).trans_lt (clk.later (sub e)),clk.later (sub e)⟩
  · intro c d b cd cb ne le
    obtain ⟨_,_,_,_,_,z,p,u,v,_,ac,bd⟩ := compare s clk g (Reach.half many false)
      (sub cd) (sub cb) (sub cb) ne le (prior cd) (prior cb)
    exact z.separation p u v ac bd
  · intro c d b h l cd cb ne le hl ch low high
    obtain ⟨a,t⟩ := persists s.affine many (ord ch)
    obtain ⟨j,_,_,_,_,z,p,u,v,r,ac,bd⟩ := compare s clk g (Reach.half many a)
      (sub cd) (sub cb) (sub hl) ne le (prior cd) (prior cb)
    have hne : c ≠ h := fun e => ch.ne (congrArg _ e)
    exact z.exclude p u v r ac bd (z.strict (fst u) (fst r) hne (t j)) low high

theorem weighted (s : Run G f L ε K T n) (clk : Clock G f L T w ω)
    (g : Scale ε K) (many : 2*(2*n+1)+1 ≤ m)
    (lr : ∀ ⦃x y⦄, G x y → left x ∧ ¬left y) :
    Sparse univ G q 33 := by
  refine AngularCount.select (l:=16) s.affine many lr ?_
  intro t F sub prior
  exact on_list (s.restrict t (fun _ _ e => e)) (clk.restrict t (fun _ _ e => e))
    g le_rfl lr sub prior

end
end Voronoi.AngularScale
