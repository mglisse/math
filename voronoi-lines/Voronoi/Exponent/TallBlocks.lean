import Voronoi.Exponent.TallSegment
import Voronoi.Exponent.SpanCuts

/-!
# Large-height exclusion from the original witnesses

Each edge is observed somewhere in each span. One last block has a
high winner for each label. The conclusion uses the horizontal boxes
but no further edge coloring.
-/

namespace Voronoi.Exponent.Tall

open Height Local Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type*} {A : α → Site E} {B : β → Site E}
variable {i : α} {j : β} {N X : E} {H K c ξ P : ℝ} {u : Units E}
variable {n C D : ℕ} {V : Finset ι} {l : ι → α} {m : ι → β}
variable {W Q R : Set E}

def Last (N : E) (S : α → Site E) (H K : ℝ) : Prop :=
  ∀ k, ∃ Y, High N (S k) Y H K ∧ ∀ j, (S j).score Y ≤ (S k).score Y

theorem Last.data {S : α → Site E} (g : Last N S H K) (unit : ‖N‖ = 1)
    (ph : 0 < H) (i : α) : ∀ k, Data N (S k) (z N (S i).p) H K := by
  obtain ⟨Y,f,win⟩ := g i
  intro k
  obtain ⟨Z,t,win'⟩ := g k
  exact t.data f unit ph (win' i) (win k)

structure Gap (L R H K ξ : ℝ) : Prop where
  pos : 0 ≤ L
  cap : R ≤ H
  length : 1 ≤ R-L
  last : (R-L)*(5*K^2/H) ≤ ξ
  first : (L+3*K)/(R-L) ≤ ξ
  tilt : (R-L)*(K/H) ≤ 1

theorem Gap.units {L R : ℝ} (g : Gap L R H K ξ) (unit : ‖N‖ = 1) (P : ℝ) :
    ∃ u : Units E, u.s.N = N ∧ u.A = R-L ∧ u.B = 1 ∧ u.base = P := by
  have p := zero_lt_one.trans_le g.length
  let s : Scale E := ⟨N,unit,1/(R-L),one_div_pos.mpr p,by
    rw [div_le_iff₀ p,one_mul]; exact g.length⟩
  exact ⟨⟨s,R-L,1,p,zero_lt_one,rfl,P⟩,rfl,rfl,rfl,rfl⟩

variable [Fintype α] [Fintype β]

theorem Precision.interval {L U : ℝ}
    (prec : Precision K c ξ n) (seed : Frame E) (unit : ‖N‖ = 1)
    (big : 1 ≤ K) (ph : 0 < H)
    (last : Last N (Sum.elim A B) H K) (proper : ∀ X, Proper A B X)
    (left : ∀ i, ∃ y ∈ V, l y = i) (right : ∀ j, ∃ y ∈ V, m y = j)
    (ws : Narrow W ξ) (qs : Narrow Q ξ) (rs : Narrow R ξ)
    (g : Gap L U H K ξ)
    (all : ∀ t ∈ Icc L U, ∀ y ∈ V, Hit N A B (l y) (m y) W Q R K c t)
    (cuts : ∀ w : Units E, CutsAt w A B V l m D)
    (many : D + (Fintype.card α + Fintype.card β)^2 < n)
    (ne : V.Nonempty) (simple : ∀ x ∈ V, ∀ y ∈ V, l x = l y → m x = m y → x = y) :
    Sparse V l m := by
  obtain ⟨y,hy⟩ := ne
  have le : L ≤ U := by linarith only [g.length]
  obtain ⟨X,hx,mk⟩ := all L ⟨le_rfl,le⟩ y hy
  let j : α ⊕ β := .inl (l y)
  have data := last.data unit ph j
  obtain ⟨w,hn,ha,hb,hp⟩ := g.units unit (z N (Sum.elim A B j).p)
  subst N
  have seg : Segment w X A B V l m W Q R K c := by
    refine ⟨left,right,?_⟩
    rw [hx,ha,add_sub_cancel]
    exact all
  have low : Low w X H K ξ := by
    refine ⟨hb,big,ph,mk.bound,?_,?_,?_,?_,?_⟩
    · exact hx.symm ▸ g.pos
    · exact hx.le.trans (le.trans g.cap)
    · rw [ha]; exact g.last
    · rw [ha,hx]; exact g.first
    · rw [ha]; exact g.tilt
  rw [← hp] at data
  exact seg.sparse seed prec low mk ws qs rs (fun a => data (.inl a))
    (fun b => data (.inr b)) (proper X) (cuts w) many ⟨y,hy⟩ simple

theorem Precision.blocks {J : Type*} {S : Finset J} {L U : J → ℝ}
    (prec : Precision K c ξ n) (seed : Frame E) (unit : ‖N‖ = 1)
    (big : 1 ≤ K) (ph : 0 < H)
    (last : Last N (Sum.elim A B) H K) (proper : ∀ X, Proper A B X)
    (left : ∀ i, ∃ y ∈ V, l y = i) (right : ∀ j, ∃ y ∈ V, m y = j)
    (ws : Narrow W ξ) (qs : Narrow Q ξ) (rs : Narrow R ξ)
    (spans : Spans S L U C) (gaps : ∀ i ∈ S, Gap (L i) (U i) H K ξ)
    (hits : ∀ i ∈ S, ∀ y ∈ V, ∃ t ∈ Icc (L i) (U i),
      Hit N A B (l y) (m y) W Q R K c t)
    (first : FewCuts V (fun y t => Hit N A B (l y) (m y) W Q R K c t) C)
    (cuts : ∀ w : Units E, CutsAt w A B V l m D)
    (many : D + (Fintype.card α + Fintype.card β)^2 < n)
    (ne : V.Nonempty) (simple : ∀ x ∈ V, ∀ y ∈ V, l x = l y → m x = m y → x = y) :
    Sparse V l m := by
  obtain ⟨k,hk,all⟩ := spans.common first hits
  exact prec.interval seed unit big ph last proper left right ws qs rs
    (gaps k hk) all cuts many ne simple

end Voronoi.Exponent.Tall
