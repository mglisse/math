import Voronoi.Stations.Failures
import Voronoi.Synchrony.Angular

/-!
# Transferring comparisons from the first end to the second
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
variable {side : S.label → Prop} {A₀ : Fin n → S.label → S.label → Finset S.label}
variable {G : S.label → S.label → Prop}
open Synchrony

def OrderAt (S : Sample R3 χ) (b : Frame R3) (c : ℝ) (w : Finset S.label → ℝ)
    (i : Finset S.label) (x : S.label) (j : Finset S.label) (x' : S.label) :=
  Reading.Separated c b.e (reading S w i x) (reading S w j x')

theorem orderAt_iff : OrderAt S b c w i x j x' ↔
    c*w i/(4*S.r i) ≤ value S b i x-value S b j x' ∧
    2*c*‖normal S i x-normal S j x'‖ ≤ value S b i x-value S b j x' := by
  simp only [OrderAt,Reading.Separated,Reading.t,Reading.gap,reading,value,real_inner_comm b.e]

namespace Series

def start (r : Fin n) : Fin (n*9+1) := Ribbon.index n 8 r 0

def test (r : Fin n) : Fin 8 ↪o Fin (n*9+1) :=
  OrderEmbedding.ofStrictMono (fun i : Fin 8 => Ribbon.index n 8 r i.succ)
    (fun _ _ h => Ribbon.same r (Fin.succ_lt_succ_iff.mpr h))

theorem first (r : Fin n) : start r < test r 0 :=
  Ribbon.same r (by decide : (0:Fin 9) < (0:Fin 8).succ)

theorem last {r r' : Fin n} (lt : r < r') : test r 7 < start r' :=
  Ribbon.later lt _ _

variable (d : Series S b s F (n*9+1))

def keep (x y : S.label) := F x y ∧ ∀ r, ¬(d.sub (test r)).bad x y

theorem cost (g : Caps S b) (left : ∀ ⦃x y⦄, F x y → side x ∧ ¬side y)
    (e : Sparse univ d.keep q m) : Sparse univ F q (n*1+m) := by
  let G := fun x y => ∃ r, (d.sub (test r)).bad x y
  have t : Sparse univ G q (n*1) := Sparse.finite
    (fun r => (d.sub (test r)).bad) (Fintype.card_fin n).le (fun _ _ r => r)
    (fun r => (d.sub (test r)).sparse g left q)
  exact (t.union e).mono fun _ _ f => or_iff_not_imp_left.mpr fun h =>
    ⟨f,fun r k => h ⟨r,k⟩⟩

theorem transfer (g : Caps S b) (h : 1000*c ≤ 1) (r r' : Fin n) (lt : r < r')
    (p : F x y) (l : d.keep x' y)
    (o : OrderAt S b c w (d.row (start r) x y) x (d.row (test r 0) x y) x) :
    OrderAt S b c w (d.row (start r) x y) x (d.row (start r') x' y) x' := by
  let i := d.row (start r) x y
  let j := d.row (start r') x' y
  let k := d.row (test r 0) x y
  let z := d.row (test r 7) x' y
  have u := d.far (start r) p
  have v := d.far (start r') l.1
  have a := d.advance (first r) p p
  have m := d.advance (last lt) l.1 l.1
  have e : value S b z x' ≤ value S b k x := le_of_not_gt fun h =>
    l.2 r ⟨l.1,x,p,h⟩
  have near : value S b k x < value S b i x := a.strict u
  have end₀ : value S b j x' < value S b z x' := m.strict (d.far _ l.1)
  have f := val_le b (S:=S) i j x x'
  have r₀ := (a.first u).trans (show value S b i x-value S b k x ≤
      ‖normal S i x-normal S j x'‖ from (sub_le_sub_left (end₀.le.trans e) _).trans f)
  have s₀ := (m.last g (d.far _ l.1)).trans (show value S b z x'-value S b j x' ≤
      ‖normal S i x-normal S j x'‖ from (sub_le_sub_right (e.trans near.le) _).trans f)
  have dir := along_second g u.hit v.hit.mem v.hit.left
    (le_trans (by linarith only [abs_nonneg (inner ℝ (S.L y).u (normal S i x))] :
      250000*|inner ℝ (S.L y).u (normal S i x)| ≤ 500000*|inner ℝ (S.L y).u (normal S i x)|)
      r₀) s₀
  refine orderAt_iff.mpr ⟨(orderAt_iff.mp o).1.trans (sub_le_sub_left (end₀.le.trans e) _),?_⟩
  have t : 99*‖normal S i x-normal S j x'‖ ≤ 100*|inner ℝ (normal S i x-normal S j x') b.e| :=
    dir.signed
  have pos₀ : 0 < inner ℝ (normal S i x) b.e-inner ℝ (normal S j x') b.e :=
    sub_pos.mpr (end₀.trans_le (e.trans near.le))
  rw [inner_sub_left,abs_of_pos pos₀] at t
  change 2*c*‖normal S i x-normal S j x'‖ ≤ value S b i x-value S b j x'
  unfold value
  linarith only [t,mul_le_mul_of_nonneg_right h (norm_nonneg (normal S i x-normal S j x')),
    norm_nonneg (normal S i x-normal S j x')]

end Series

end
end Voronoi.Stations
