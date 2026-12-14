import Voronoi.Log.Bracket

/-!
# Orders and common cuts tested on small sets
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}

/-- A list of at most n labels at each endpoint suffices. -/
def Charged (E : Finset α) (v w : α → β) (n : ℕ) :=
  ∃ L R : β → Finset α, (∀ y, (L y).card ≤ n) ∧ (∀ y, (R y).card ≤ n) ∧
    ∀ e ∈ E, e ∈ L (v e) ∨ e ∈ R (w e)

namespace Cut

/-- The order on edges can depend on the layer. The comparisons and
cuts apply to all tested sets at that layer whenever a test succeeds. -/
structure Data (α ι : Type) (h : ℕ) where
  P : ι → α → α → Prop
  tournament : Tournament P
  p : ι → α × α → ℝ
  A : ι → Finset ℝ
  mem : ∀ i e, p i e ∈ A i
  size : ∀ i, (A i).card ≤ 2^h


variable [Fintype ι]
variable {D : Data α ι h} {E S T : Finset α} {U W : Finset ι}
variable {i : ι} {e f x y : α} {z : α → ℝ} {a c : Four α} {v w : α → β}

structure Realizes (D : Data α ι h) (T : Finset α) (i : ι) (z : α → ℝ) : Prop where
  lt : ∀ {e f}, e ∈ T → f ∈ T → D.P i e f → z e < z f
  cut : ∀ {e f}, e ∈ T → f ∈ T → e ≠ f →
    min (z e) (z f) ≤ D.p i (e,f) ∧ D.p i (e,f) ≤ max (z e) (z f)

/-- A cut cannot separate interlaced pairs of occurrences of two
different labels on one side. -/
def Nested (v : α → β) (T : Finset α) (z : α → ℝ) : Prop :=
  ∀ ⦃a b c d⦄, a ∈ T → b ∈ T → c ∈ T → d ∈ T →
    v a = v c → v b = v d → z a < z b → z b < z c → z c < z d → v b = v c

def Good (D : Data α ι h) (v w : α → β) (E : Finset α) (k : ℕ) : Prop :=
  ∀ T ⊆ E, T.card ≤ 4 → ∀ U : Finset ι, k < U.card →
    ∃ i ∈ U, ∃ z, Realizes D T i z ∧ Nested v T z ∧ Nested w T z

omit [Fintype ι] in
theorem Good.flip (a : Good D v w E k) : Good D w v E k := by
  intro T sub small U hu
  obtain ⟨i,hi,z,r,l,h⟩ := a T sub small U hu
  exact ⟨i,hi,z,r,h,l⟩

noncomputable def Data.rank (D : Data α ι h) (i : ι) (r : α × α) : ℕ :=
  Ordered.rank (D.A i) (D.p i r)

omit [Fintype ι] in
theorem Data.bound (D : Data α ι h) (i : ι) (r : α × α) : D.rank i r < 2^h :=
  (Ordered.rank_lt (D.mem i r)).trans_le (D.size i)

omit [Fintype ι] in
theorem Data.high (D : Data α ι h) (i : ι) (r : α × α) : D.rank i r + 1 < 2^(h+1) := by
  have v := D.bound i r
  rw [pow_succ]
  omega

omit [Fintype ι] in
theorem Realizes.between (r : Realizes D T i z) (me : e ∈ T) (mf : f ∈ T) (p : D.P i e f) :
    z e ≤ D.p i (e,f) ∧ D.p i (e,f) ≤ z f := by
  have g := r.cut me mf (D.tournament.diff _ _ _ p)
  rwa [min_eq_left (r.lt me mf p).le,max_eq_right (r.lt me mf p).le] at g

def SimplePair (v w : α → β) (E : Finset α) :=
  ∀ ⦃e f⦄, e ∈ E → f ∈ E → v e = v f → w e = w f → e = f

theorem SimplePair.flip (p : SimplePair v w E) : SimplePair w v E :=
  fun _ _ he hf a b => p he hf b a

/-- The four reference edges and their comparisons are fixed
before any test on a subset of edges. -/
structure Span (D : Data α ι h) (v : α → β) (E : Finset α) (e : α)
    (a : Four α) (U : Finset ι) : Prop where
  outer : ∀ x ∈ a.list, x ∈ E ∧ v x = v e
  order : ∀ i ∈ U, OrderedPair D.P i e a

omit [Fintype ι] in
theorem Span.sub (r : Span D v E e a U) : a.list ⊆ E :=
  fun _ hx => (r.outer _ hx).1

omit [Fintype ι] in
theorem Span.restrict (r : Span D v E e a U) (s : W ⊆ U) : Span D v E e a W :=
  ⟨r.outer,fun _ hi => r.order _ (s hi)⟩

noncomputable def star (E : Finset α) (v : α → β) (y : β) :=
  E.filter fun x => v x = y

omit [Fintype ι] in
theorem star_member {p : β} (he : e ∈ star E v p) (sub : a.inside (star E v p)) :
    ∀ x ∈ a.list, x ∈ E ∧ v x = v e := by
  intro x hx
  obtain ⟨mem,eq⟩ := mem_filter.mp (a.sub sub hx)
  exact ⟨mem,eq.trans (mem_filter.mp he).2.symm⟩

end Cut

end Voronoi.Log
