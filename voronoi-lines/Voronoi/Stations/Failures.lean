import Voronoi.Stations.Straddle
import Voronoi.Exponent.BoundedStars

/-!
# One failure per first label in eight steps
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

structure Series (S : Sample R3 χ) (b : Frame R3) (s : ℝ)
    (F : S.label → S.label → Prop) (n : ℕ) where
  row : Fin n → S.label → S.label → Finset S.label
  band : Fin n → Set ℝ
  ordered : ∀ ⦃r r'⦄, r < r' → Ordered (band r) (band r')
  far : ∀ r ⦃x y⦄, F x y → Far S s (row r x y) x y
  range : ∀ r ⦃x y⦄, F x y → pos S (row r x y) y ∈ band r
  advance : ∀ ⦃r r'⦄, r < r' → ∀ ⦃x y z⦄, F x y → F x z →
    Advance S b (row r x y) x y (row r' x z)

namespace Series

def sub (d : Series S b s F n) (r : Fin m ↪o Fin n) : Series S b s F m :=
  ⟨fun i => d.row (r i),fun i => d.band (r i),fun _ _ lt => d.ordered (r.strictMono lt),
    fun _ => d.far _,fun _ => d.range _,fun _ _ lt => d.advance (r.strictMono lt)⟩

variable (d : Series S b s F 8)

def bad (x y : S.label) :=
  F x y ∧ ∃ x', F x' y ∧ value S b (d.row 0 x' y) x' < value S b (d.row 7 x y) x

/-- Step 6 on one incident edge gives the reference normal for both. -/
theorem witnesses (g : Caps S b) (e : F x z) (a : d.bad x y)
    (r : Fin 8) (l : 0 < r) (u : r < 5) :
    Straddle S b s (d.band r) (normal S (d.row 5 x z) x) y := by
  obtain ⟨f,x',f',h⟩ := a
  have p := d.far 5 e
  have m := d.advance (show (5:Fin 8) < 6 by decide) e f
  have w := d.advance (show (6:Fin 8) < 7 by decide) f f
  have v := m.anchor g p (d.far 6 f) w
  refine ⟨⟨_,x,d.far r f,d.range r f,above g (d.far r f) p.hit.mem p.hit.left
    (d.advance u f e)⟩,⟨_,x',d.far r f',d.range r f',?_⟩⟩
  exact below g (d.far r f') p.hit.mem p.hit.left (d.far 0 f') (d.advance l f' f')
    (h.trans ((w.strict (d.far 6 f)).trans (m.strict p))) (v.trans (sub_le_sub_left h.le _))

theorem single (g : Caps S b) (a : d.bad x y) (c : d.bad x z) : y = z := by
  let r (i : Fin 4) : Fin 8 := ⟨i.val+1,by omega⟩
  have p := d.far 5 a.1
  refine unique g (g.near _ p.hit.mem _ p.hit.left) (fun i => d.band (r i))
    (fun _ _ lt => d.ordered (show r _ < r _ from Fin.mk_lt_mk.mpr (Nat.add_lt_add_right lt 1)))
    (fun i => d.witnesses g a.1 a _ ?_ ?_) (fun i => d.witnesses g a.1 c _ ?_ ?_)
  all_goals simp only [r,Fin.lt_def]; norm_num <;> omega

theorem sparse (g : Caps S b) (left : ∀ ⦃x y⦄, F x y → side x ∧ ¬side y)
    (q : ℕ) : Sparse univ d.bad q 1 :=
  Sparse.single (side:=side) (fun _ _ h => left h.1) (fun _ _ _ a c => d.single g a c)

end Series

end
end Voronoi.Stations
