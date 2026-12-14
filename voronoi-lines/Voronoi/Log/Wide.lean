import Voronoi.Log.ChartRule
import Voronoi.Exponent.WideRule

/-!
# Testing comparable costs uniformly over the target graph parameter
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
open Set NearFoot Height Nearest Local
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {N M X Y : E} {i j : Finset S.label} {x y : S.label}
variable {α β K H C d r δ η ε θ γ μ : ℝ} {q n b : ℕ}

variable {o : Finset S.label} {u : Node S N} {κ ζ : ℝ} {A : Annuli n κ}
variable {F : S.label → S.label → Prop} {D l m L : ℕ} {a c : Fin (S.k+2)}

variable {s : Scale E} {J R B : ℝ} {v w : S.label} {T : E}
variable {u' : ℕ}

namespace Foot

theorem wide_rows (seed : Frame E) (test : Tight.CloseTest E q D 4 1 ε)
    (big : Middle.layers (defects q D) ≤ n)
    (f : Wide ε B R) (pe : 0 < η) (tiny : 240*θ ≤ η) (small : 10*B*θ ≤ η)
    (gap : 64 ≤ ε^2*K)
    (code : E → Fin m)
    (close : ∀ X Y, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 → code X = code Y → ‖X-Y‖ < ε/4)
    (many : Fintype.card (Fin m)*(n+1) < b) :
    RangeRule E u' b (16*(Fintype.card (Fin m)^b*Display.cost n)) η α θ K (fun d r => R*d ≤ r) := by
  refine ⟨?_⟩
  intro S N o u κ A F d t le pd w
  refine Sample.by_roles (S:=S) ?_ ?_
  · intro x y g
    obtain ⟨_,h,_⟩ := w g ⟨0,Nat.zero_lt_of_lt many⟩
    exact h.hit.ne_color
  intro r' v' diff
  let P (c : Fin m) (k) (x y) :=
    ∃ i, Row u η d i x y ∧ R*d ≤ S.d i ∧
      u.radius i ∈ Icc (A.lo k) (A.hi k) ∧ code (u.ray i) = c
  refine Sparse.steps P many ?_ ?_
  · intro x y h k
    obtain ⟨i,g,b,z⟩ := w h.2.2 k
    exact ⟨_,i,g,b,z,rfl⟩
  intro c e
  let W (x y : S.label) := S.RolesAt r' v' F x y ∧ ∀ k, P c (e k) x y
  have roles : RoleGraph S W r' v' := ⟨diff,fun _ _ h => ⟨h.1.1,h.1.2.1⟩⟩
  by_cases used : ∃ x y, W x y
  case neg => exact Sparse.empty fun x y g => used ⟨x,y,g⟩
  obtain ⟨x,y,pin⟩ := used
  have picks (k) (a b) (h : W a b) := h.2 k
  unfold P at picks
  choose! pick row large dist tag using picks
  have allunit (k) (a b) (h : W a b) : ‖u.ray (pick k a b)‖ = 1 :=
    Node.ray_unit ((A.lo_pos _).trans_le (dist k a b h).1)
  let sel : Fin (n+1) ↪o Fin b := OrderEmbedding.ofStrictMono
    (fun k => e k.castSucc) (fun _ _ a => e.strictMono (Fin.castSucc_lt_castSucc_iff.mpr a))
  let U := A.select sel
  let s : Scale E := ⟨N,t.unit,B*d,mul_pos f.pb pd,f.scale t (row 0 x y pin) pe small⟩
  have gk := gap.trans (mul_le_mul_of_nonneg_left le (sq_nonneg _))
  have pk : 0 < κ := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) gk) (sq_nonneg _)
  have p : 0 < κ/8 := by positivity
  have l : 2*4*(κ/8) ≤ κ := by linarith
  let V := transfer U s.pos (le_refl 4) p l
  let i := pick 0 x y
  let T := u.ray i
  have unit : ‖T‖ = 1 := allunit 0 x y pin
  obtain ⟨g,gn,gt,_⟩ := seed.with_axes t.unit unit (u.ray_flat t.unit _) 0
  have dir : Transverse g T 1 0 :=
    ⟨by rw [one_smul,zero_smul,add_zero]; exact gt.symm,one_pos,le_rfl,by norm_num⟩
  have size : d ≤ s.D := by
    change d ≤ B*d
    linarith only [mul_le_mul_of_nonneg_right f.big pd.le]
  have endpt (k) : κ*U.hi k ≤ d :=
    (A.gaps (e.strictMono (Fin.castSucc_lt_last k))).trans
      ((dist (Fin.last (n+1)) x y pin).1.trans (row _ _ _ pin).radius)
  have fine := f.fine gk size endpt p l
  let order := fun k => slope s g (S.Y s i) T (V.lo k) ∘ S.L
  refine Panel.anchored (q:=q) roles big pin ⟨order,order,?_⟩
  rintro G ⟨h,a,rfl,rfl⟩
  let z : WideRows u U G η d R ε :=
    ⟨fun k e => pick k.castSucc (G.x e) (G.y e),
     fun k j => row k.castSucc _ _ (h j),fun k j => large k.castSucc _ _ (h j),
     fun k j => dist k.castSucc _ _ (h j),
     fun k a j g => (close _ _ (allunit _ _ _ (h a)).le (allunit _ _ _ (h g)).le
       ((tag k.castSucc _ _ (h a)).trans (tag j.castSucc _ _ (h g)).symm)).le⟩
  have tiny' := (row 0 _ _ pin).small t pe tiny
  have wins := z.annular a f t (s:=s) rfl rfl pd gk p l
  refine test.order wins fine dir unit (by norm_num) ?_
    (fun k => (z.site a f t rfl rfl pd tiny' k).1) ?_
  · have ne : s.N = N := rfl
    rw [Scale.P,Scale.axis_apply,ne,← gn,g.Ne,mul_zero,zero_smul,add_zero,g.norme]
  · rw [gn]
    exact fun k => (z.site a f t rfl rfl pd tiny' k).2

theorem comparable [ProperSpace E] (seed : Frame E) (cuts : AnnularCuts E q D) (pe : 0 < η) :
    ∃ α₀ θ₀ : ℝ, 0 < α₀ ∧ 0 < θ₀ ∧ ∀ {α θ ζ}, α ≤ α₀ → θ ≤ θ₀ → ζ ≤ 1/2 →
      ∃ n l K, ∀ u, Comparable E u n l η α θ ζ K := by
  obtain ⟨ε,c⟩ := Tight.uniform cuts (by norm_num : (1:ℝ) ≤ 4) (by norm_num : (0:ℝ) < 1)
  obtain ⟨B,R,f⟩ := wide c.pos c.small
  have p := f.pb
  have pr : 0 < R := by linarith only [f.far]
  have px := f.pos
  let C := max 10 (max (10/η) (max (8*R) (5*R^2)))
  have big : 10 ≤ C := le_max_left _ _
  have g : max (10/η) (max (8*R) (5*R^2)) ≤ C := le_max_right _ _
  have z := (le_max_right _ _).trans g
  obtain ⟨n,l,J,rule⟩ := Chart.chart_rule cuts seed (show 1 ≤ 4*C by linarith only [big])
  obtain ⟨m,code,close⟩ := mesh E 1 (by positivity : 0 < ε/4)
  let K := max 2 (max (2*(6+3000/η)*J) (64/ε^2))
  have large : 2 ≤ K := le_max_left _ _
  have k : max (2*(6+3000/η)*J) (64/ε^2) ≤ K := le_max_right _ _
  have h : 64 ≤ ε^2*K := by
    rw [mul_comm]
    exact (div_le_iff₀ (sq_pos_of_pos px)).mp ((le_max_right _ _).trans k)
  refine ⟨η/(1000*R),min (1/8) (min (η/240) (η/(10*B))),by positivity,by positivity,?_⟩
  intro α θ ζ a t small
  obtain ⟨cap,hi,lo⟩ := (le_min_iff.mp t).imp_right le_min_iff.mp
  have e : 240*θ ≤ η := by linarith only [hi]
  have v (u : ℕ) := bounded_rows (α:=α) (R:=R) pe
    (by linarith only [(le_div_iff₀ (by positivity)).mp a]) cap e big
    ((le_max_left _ _).trans g) ((le_max_left _ _).trans z) ((le_max_right _ _).trans z)
    (rule u) large ((le_max_left _ _).trans k)
  have w (u : ℕ) := wide_rows (u':=u) (α:=α) seed c le_rfl f pe e
    (by linarith only [(le_div_iff₀ (by positivity)).mp lo]) h code close (Nat.lt_succ_self _)
  exact ⟨_,_,K,fun u => range_split small (v u) (w u) (by linarith only [large])⟩

end Foot

end Voronoi.Log
