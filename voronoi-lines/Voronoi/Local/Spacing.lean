import Voronoi.Local.Geography
import Voronoi.Local.Pieces

/-!
# Two disjoint pressure intervals and six separated ranks
-/

namespace Voronoi.Local

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {A₀ : Finset R3} {C₀ : Finset S.label → Finset R3} {r₀ : Finset S.label → ℕ}
variable {F₀ : Finset (Finset S.label)} {o : Finset S.label → Finset S.label}
open Stations

structure Rows (P : Angles) (S : Sample R3) (c J K δ : ℝ)
    (a t : Finset S.label → ℝ) : Prop extends Group S c J a t where
  faces : ∃ U, Travel.Cap S U
  law : Law K S t
  pk : 2 ≤ K
  diam : ∀ i ∈ S.M, ∀ j ∈ S.M, Dyadic.idx (S.d i) < Dyadic.idx (S.d j) →
    max (8*K) (K*(2*Falling.threshold P))*S.d i < S.d j ∧ 20000000*S.d i ≤ δ*S.d j ∧
    Stations.factor J*(2*Falling.threshold P*S.d i) ≤ δ*S.d j

namespace Rows
variable (v : Rows P S c J K δ a t)
include v

theorem sub (b : I ⊆ S.M) : Rows P (S.within I b) c J K δ a t := by
  obtain ⟨U,h⟩ := v.faces
  exact ⟨v.toGroup.sub b,⟨U,h.unit,fun _ m => h.near _ (b m)⟩,
    v.law.sub b,v.pk,fun _ m _ l => v.diam _ (b m) _ (b l)⟩

theorem margins (mi : i ∈ S.M) (mj : j ∈ S.M) (h : row S i < row S j) :
    (8*K)*S.d i < S.d j ∧ K*Falling.left P S i < S.d j := by
  have b := (v.diam _ mi _ mj (idx_lt h)).1
  refine ⟨(mul_le_mul_of_nonneg_right (le_max_left ..) (S.positive_d _ mi).le).trans_lt b,?_⟩
  have e := mul_le_mul_of_nonneg_left (Falling.ends P mi).2
    (by linarith only [v.pk] : 0 ≤ K)
  rw [← mul_assoc K] at e
  exact e.trans_lt ((mul_le_mul_of_nonneg_right (le_max_right ..)
    (S.positive_d _ mi).le).trans_lt b)

theorem gap (mi : i ∈ S.M) (mj : j ∈ S.M) (h : row S i < row S j) :
    4*row S i ≤ row S j ∧ K*row S i < row S j ∧ K*S.d i ≤ S.d j := by
  obtain ⟨f,_⟩ := v.margins mi mj h
  have e := mul_le_mul_of_nonneg_right v.pk (S.positive_d _ mi).le
  have y := mul_le_mul_of_nonneg_left (limits mi).1 (show 0 ≤ K by linarith only [v.pk])
  refine ⟨?_,?_,?_⟩
  · linarith only [f,e,(limits mi).1,(limits mj).2,pos S i]
  · linarith only [f,e,y,(limits mj).2,S.positive_d _ mi]
  linarith only [f,e,S.positive_d _ mi]

theorem left_gap (mi : i ∈ S.M) (mj : j ∈ S.M)
    (e : Falling.left P S i < Falling.left P S j) :
    K*Falling.left P S i < Falling.left P S j := by
  have z := (v.gap mi mj ((left_lt P).mp e)).2.1
  have b := mul_lt_mul_of_pos_left z (mul_pos (by norm_num : (0:ℝ) < 2) (Falling.threshold_pos P))
  rw [mul_left_comm] at b
  exact b

theorem step (p : Setup c ε η J) (_mi : i ∈ S.M) (mj : j ∈ S.M) (mk : k ∈ S.M)
    (g : t i ≤ Falling.left P S k) (e : Falling.left P S k < Falling.left P S j) :
    stepsize S t J δ i j := by
  have cost := (v.diam _ mk _ mj (idx_lt ((left_lt P).mp e))).2.2
  exact (mul_le_mul_of_nonneg_left (g.trans (Falling.ends P mk).2)
    (mul_pos (by norm_num) p.jp).le).trans cost

theorem fork (h : Cells S C₀) (mi : i ∈ S.M) (mj : j ∈ S.M) (ml : l ∈ S.M) (mk : k ∈ S.M)
    (s : C₀ i ⊆ C₀ j) (u : Falling.left P S i < Falling.left P S j)
    (b : Above (Falling.left P S) t C₀ j l) (d : Above (Falling.left P S) t C₀ l k)
    (g : Tree S.M (Falling.left P S) t C₀) : t i ≤ K*t k := by
  apply h.pressure v.law mi mj mk s (b.2.trans d.2)
  · have f := (v.margins mi mj ((left_lt P).mp u)).1
    linarith only [f, mul_le_mul_of_nonneg_right v.pk (S.positive_d _ mi).le,S.positive_d _ mi]
  · have u₀ := (g.increase mj b).trans (g.increase ml d)
    have f := (v.margins mj mk ((left_lt P).mp u₀)).1
    linarith only [f, mul_le_mul_of_nonneg_right v.pk (S.positive_d _ mj).le,S.positive_d _ mj]
  exact (mul_le_mul_of_nonneg_left b.1 (by linarith only [v.pk] : 0 ≤ K)).trans_lt
    (v.margins ml mk ((left_lt P).mp (g.increase ml d))).2

end Rows

def Placed (P : Angles) (c J K η : ℝ) (S : Sample R3) :=
  ∃ a t C₀, Rows P S c J K (unitCost η (levels S.n)) a t ∧ Cells S C₀

theorem placed (V : Motion) (P : Angles) (p : Setup c ε η J)
    (low : 100*c ≤ (P.atQ 0).δ) (l : 128000000*c ≤ 1) (tiny : Falling.threshold P*c ≤ 1)
    (K : ℝ) : Guard.Bound (χ:=none) (Placed P c J K η) := by
  refine (ready V P p low).layers (Repetition.Small.const 6) ?_
  rintro S ⟨a,t,C₀,v,h⟩
  have g := h.tree (P:=P) (t:=t) (fun _ m => Falling.strict_of_group v.toGroup tiny m)
  obtain ⟨r₀,d⟩ := ranks C₀ g.start
  let z := fun i => (⟨r₀ i % 6,by omega⟩ : Fin 6)
  refine ⟨Fin 6,z,(card_le_univ _).trans (by simp),?_⟩
  intro i _
  have sub : (S.piece z i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have eq (j) (m : j ∈ (S.piece z i).M) : r₀ j % 6 = r₀ i % 6 :=
    congrArg Fin.val (mem_fiber.mp m).2
  have b := g.layers d K (by linarith only [v.pk]) (fun _ m _ u => v.left_gap m u)
    (fun _ x _ y _ m _ z s e r t => v.fork h x y m z s e r t g)
    (fun _ x _ y _ w => v.step p x y w) sub (fun _ x _ y => (eq _ x).trans (eq _ y).symm)
  obtain ⟨pd,cost⟩ := Paths.budget p.ph (levels_pos S.n)
  refine ⟨a,t,C₀,r₀,⟨v.toGroup.sub sub,p,l,pd,cost,?_,?_⟩,(v.sub sub).faces,
    fun _ m _ u e => (v.gap (sub m) (sub u) e).1,h.sub sub,b⟩
  · intro j mj k mk gap
    have e := S.positive_d _ (sub mj)
    change 1000000*S.d j ≤ unitCost η (levels S.n)*S.d k
    linarith only [e,(v.diam _ (sub mj) _ (sub mk) (Plateaus.bands e gap)).2.1]
  intro j _ k _ e
  exact (lt_irrefl _ e).elim

def Banded (P : Angles) (c J K η : ℝ) (S : Sample R3) :=
  ∃ a t, Rows P S c J K (unitCost η (levels S.n)) a t

theorem banded (V : Motion) (P : Angles) (p : Setup c ε η J)
    (low : 100*c ≤ (P.atQ 0).δ) (l : 128000000*c ≤ 1) (tiny : Falling.threshold P*c ≤ 1)
    (K : ℝ) : Guard.Bound (χ:=none) (Banded P c J K η) := by
  obtain ⟨m,pack⟩ := Spatial.packing R3 8
  refine (placed V P p low l tiny K).partition (m*2+1) ?_
  rintro S ⟨a,t,h⟩
  obtain ⟨z,size,d⟩ := Local.grids pack S
  refine ⟨ℕ,z,?_,?_⟩
  · convert size using 1
    congr 2
    exact Subsingleton.elim _ _
  intro i mi
  obtain ⟨C₀,hc⟩ := d _ mi
  have sub : (S.piece z i).M ⊆ S.M := fun _ m => (mem_fiber.mp m).1
  exact ⟨a,t,C₀,h.sub sub,hc⟩

end
end Voronoi.Local
