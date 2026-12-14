import Voronoi.Exponent.AngularChoice
import Voronoi.Exponent.Runs

/-!
# Avoiding all angular transition ranges and witness cuts

The only external fact in this part is the bounded one-variable
decomposition for a *single* pair. Neither the work interval nor the
choice of signs for a comparison is included in that input.
-/

namespace Voronoi.Exponent.Angular

open Set
open scoped Classical

variable {α E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m q n : ℕ} {u v t w : ℝ} {a z : Fin n → ℝ} {f : Frame E}

structure Decomposition (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q : ℕ) where
  m : ℕ
  one : 1 ≤ m
  numCuts : ℕ
  decompose : ∀ {α : Type} (V : Finset α), V.card ≤ 9*q+6 →
    ∀ (f : Frame E) (L : α → Site E) (i j : α) (ε : ℝ), 0 < ε →
    ∃ C : Finset ℝ, C.card ≤ numCuts ∧ ∀ u v : ℝ, 0 < u →
      (∀ s ∈ Icc u v, s ∉ C) →
      (∃ t ∈ Icc u v, ∃ r x, Point f V L i j ε t r x) →
      ∃ R W : ℝ → ℝ, Monomials.Piece R (m:ℝ) m u v ∧ ContinuousOn W (Icc u v) ∧
        ∀ t ∈ Icc u v, Point f V L i j ε t (R t) (W t)

namespace Decomposition

variable (d : Decomposition E q)

/-- One forbidden span for each cut, plus one per direction or
offset comparison. -/
def count := (9*q+6)^2*(d.numCuts+2)+1
noncomputable def factor := Monomials.factor (d.m:ℝ) d.m

theorem positive : (1:ℝ) ≤ d.m := by exact_mod_cast d.one

theorem enough : 1 ≤ d.factor := by
  have b := one_le_pow₀ (n:=d.m) (by norm_num : (1:ℝ) ≤ 4)
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le d.positive d.positive)
    (one_le_mul_of_one_le_of_one_le b b)

theorem comparison {R : ℝ → ℝ} (s : Monomials.Piece R (d.m:ℝ) d.m u v)
    (pos : 0 < u) (wide : (d.m:ℝ)*d.m*u < v) (margin : 16*u ≤ v)
    (ht : t ∈ Icc (4*u/2) (2*(4*u))) :
    Monomials.Within d.factor (R t) (R (4*u)) := by
  obtain ⟨p,r,diff,mi,ni,sel⟩ := s.balance
  have w : Monomials.Within 4 t (4*u) :=
    ⟨by linarith only [pos,ht.1],by positivity,by linarith only [pos,ht.2],
      by linarith only [pos,ht.1]⟩
  exact Monomials.wide_interval pos wide d.positive sel diff mi ni
    ⟨by linarith only [ht.1,pos],by linarith only [ht.2,margin,pos]⟩
    ⟨by linarith only [pos],by linarith only [margin,pos]⟩ w (by norm_num)

end Decomposition

/-- After one failure of stability the term linear in the slope
dominates throughout every later candidate. -/
theorem later_stable (p : 0 < t) (gap : 100*t ≤ w) {v : E}
    (fail : ¬ f.Stable v t) : f.Stable v w := by
  have big : |inner ℝ v f.N| < 10*t*|inner ℝ v f.T| :=
    lt_of_not_ge (fun e => fail (Frame.stable_of_separated p.le (.inr e)))
  apply Frame.stable_of_separated (by linarith only [gap,p])
  exact .inl (by linarith only [big,mul_le_mul_of_nonneg_right gap (abs_nonneg (inner ℝ v f.T))])

structure Spans (a z : Fin n → ℝ) (m : ℕ) : Prop where
  pos : ∀ k, 0 < a k
  size : ∀ k, 4*(4*a k) ≤ 1
  wide : ∀ k, (m:ℝ)*m*a k < z k
  margin : ∀ k, 16*a k ≤ z k
  gap : ∀ ⦃k l⦄, k < l → 100*z k ≤ a l

namespace Spans

variable (s : Spans a z m)
include s

theorem separated {k l} (lt : k < l) (ht : t ∈ Icc (a k) (z k))
    (hw : w ∈ Icc (a l) (z l)) : 100*t ≤ w :=
  (mul_le_mul_of_nonneg_left ht.2 (by norm_num : (0:ℝ) ≤ 100)).trans ((s.gap lt).trans hw.1)

theorem disjoint {k l} (ne : k ≠ l) :
    Disjoint (Icc (a k) (z k)) (Icc (a l) (z l)) := by
  apply Set.disjoint_left.mpr
  intro t ht hw
  have p := (s.pos k).trans_le ht.1
  rcases ne.lt_or_gt with lt|lt
  · linarith only [p,s.separated lt ht hw]
  · linarith only [p,s.separated lt hw ht]

theorem unique {v : E} {k l}
    (x : ¬∀ t ∈ Icc (a k) (z k), f.Stable v t)
    (y : ¬∀ t ∈ Icc (a l) (z l), f.Stable v t) : k = l := by
  push Not at x y
  obtain ⟨t,ht,u⟩ := x
  obtain ⟨w,hw,h⟩ := y
  rcases lt_trichotomy k l with lt|eq|lt
  · exact (h (later_stable ((s.pos k).trans_le ht.1) (s.separated lt ht hw) u)).elim
  · exact eq
  · exact (u (later_stable ((s.pos l).trans_le hw.1) (s.separated lt hw ht) h)).elim

theorem choose {numCuts : ℕ} {V : Finset α} (small : V.card ≤ 9*q+6)
    (many : (9*q+6)^2*(numCuts+2) < n) (f : Frame E) (L : α → Site E)
    (cuts : α → α → Finset ℝ) (bound : ∀ i j, (cuts i j).card ≤ numCuts) :
    ∃ k, (∀ i ∈ V, ∀ j ∈ V, ∀ t ∈ Icc (a k) (z k), t ∉ cuts i j) ∧
      (∀ i ∈ V, ∀ j ∈ V, ∀ t ∈ Icc (a k) (z k), f.Stable ((L i).u-(L j).u) t) ∧
      (∀ i ∈ V, ∀ j ∈ V, ∀ t ∈ Icc (a k) (z k), f.Stable ((L i).p-(L j).p) t) := by
  let D := V ×ˢ V
  let C := D.biUnion fun ij => cuts ij.1 ij.2
  let A := D ×ˢ (Finset.univ : Finset Bool)
  let v (e : (α × α) × Bool) :=
    if e.2 then (L e.1.1).u-(L e.1.2).u else (L e.1.1).p-(L e.1.2).p
  let P (e) (k) := ∀ t ∈ Icc (a k) (z k), f.Stable (v e) t
  have num : C.card + A.card < (Finset.univ : Finset (Fin n)).card := by
    have d : D.card ≤ (9*q+6)^2 := by
      rw [show D = V ×ˢ V by rfl,Finset.card_product,pow_two]
      exact Nat.mul_le_mul small small
    have c := Storage.union_card_le D (fun ij => cuts ij.1 ij.2) (fun _ _ => bound _ _)
    change C.card ≤ D.card*numCuts at c
    have p : A.card = D.card*2 := by simp [A]
    rw [Finset.card_univ,Fintype.card_fin,p]
    exact lt_of_le_of_lt ((Nat.add_le_add_right c _).trans
      ((Nat.mul_add _ _ _).ge.trans (Nat.mul_le_mul_right _ d))) many
  obtain ⟨k,_,free,ok⟩ := Local.select_run (P:=P) (I:=fun k => Icc (a k) (z k)) num
    (fun _ _ _ _ ne => s.disjoint ne) (fun _ _ _ _ _ _ => s.unique)
  refine ⟨k,?_,?_,?_⟩
  · intro i hi j hj t ht e
    exact free t ht (Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,e⟩)
  · intro i hi j hj
    exact ok ((i,j),true) (by simp [A,D,hi,hj])
  · intro i hi j hj
    exact ok ((i,j),false) (by simp [A,D,hi,hj])


omit s in
theorem chosen {V : Finset α} {F : α → α → Prop} {left : α → Prop} {ε : ℝ}
    (d : Decomposition E q) (small : V.card ≤ 9*q+6) (spans : Spans a z d.m)
    (many : d.count ≤ n) (L : α → Site E) (pe : 0 < ε)
    (orient : ∀ k, ∀ i j, edge F left V i j →
      statistic f L (4*a k) i ≤ statistic f L (4*a k) j)
    (near : ∀ k, ∀ i ∈ V, Small f (L i) ε (4*a k))
    (hit : ∀ k, ∀ i j, edge F left V i j → ∃ t ∈ Icc (a k) (z k), ∃ r x,
      Point f V L i j ε t r x) :
    ∃ k, Chosen F left V f L (4*a k) d.factor ε := by
  choose cuts bound dec using fun i j => d.decompose V small f L i j ε pe
  obtain ⟨k,free,dir,off⟩ := spans.choose small many f L cuts bound
  have pos := spans.pos k
  have margin := spans.margin k
  have outer : Icc (4*a k/4) (4*(4*a k)) ⊆ Icc (a k) (z k) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have inner : Icc (4*a k/2) (2*(4*a k)) ⊆ Icc (a k) (z k) :=
    Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨k,⟨by positivity,spans.size k,orient k,near k,
    fun _ hi _ hj _ ht => dir _ hi _ hj _ (outer ht),
    fun _ hi _ hj _ ht => off _ hi _ hj _ (outer ht),?_⟩⟩
  intro i j e
  obtain ⟨R,W,r,w,actual⟩ := dec i j _ _ pos (free i e.1 j e.2.1) (hit k i j e)
  exact ⟨R,W,r.cont.mono inner,w.mono inner,fun t ht =>
    ⟨actual t (inner ht),d.comparison r pos (spans.wide _) margin ht⟩⟩

end Spans
end Voronoi.Exponent.Angular
