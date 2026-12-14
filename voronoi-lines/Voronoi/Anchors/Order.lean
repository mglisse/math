import Voronoi.Anchors.Blocks

/-!
# A second quantity monotone up to a constant
-/

namespace Voronoi.Anchors

open Finset Exponent Exponent.Count Nearest Budget Orders Short Polar
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {k m b n h D r q l : ℕ} {K R H c C δ M ε s η : ℝ} {N : R3}
variable {L B : ℝ} {a : Finset S.label → ℝ}

def Weak (forward : Bool) (B u v : ℝ) :=
  if forward then u ≤ B*v else v ≤ B*u

def index (forward : Bool) (u : ℝ) := if forward then Dyadic.idx u else -Dyadic.idx u

variable {forward : Bool} {u v : ℝ}

theorem index_le (gap : B ≤ 2^k) (pu : 0 < u) (pv : 0 < v)
    (same : Dyadic.color k u = Dyadic.color k v) (ord : Weak forward B u v) :
    index forward u ≤ index forward v := by
  cases forward
  · simp only [Weak, Bool.false_eq_true, if_false] at ord
    simp only [index,Bool.false_eq_true,if_false,neg_le_neg_iff]
    exact le_of_not_gt fun lt => (Dyadic.gap gap pu pv same lt).not_ge ord
  · exact le_of_not_gt fun lt => (Dyadic.gap gap pv pu same.symm lt).not_ge ord

theorem sep_indices (A : Series S (β S N) n K)
    (pos : ∀ i ∈ S.M, 0 < a i)
    (same : ∀ i ∈ S.M, ∀ j ∈ S.M, Dyadic.color k (a i) = Dyadic.color k (a j))
    (gap : R ≤ 2^k) {f : Fin m → Fin n}
    (lt : ∀ ⦃t u⦄, t < u → ∀ i ∈ A.part (f t), ∀ j ∈ A.part (f u),
      index forward (a i) < index forward (a j)) :
    ∃ B : Series S a m R, ∀ ⦃x y⦄, A.record x y → B.record x y := by
  let g (t : Fin m) := f (if forward then t else t.rev)
  have order ⦃t u⦄ (e : t < u) (i) (hi : i ∈ A.part (g t)) (j) (hj : j ∈ A.part (g u)) :
      Dyadic.idx (a i) < Dyadic.idx (a j) := by
    cases forward
    · simpa only [index,Bool.false_eq_true,if_false,neg_lt_neg_iff] using
        lt (Fin.rev_lt_rev.mpr e) j hj i hi
    · exact lt e i hi j hj
  let D : Series S a m R :=
    ⟨A.part ∘ g,fun _ => A.sub _,fun _ => A.full _,fun _ _ e _ hi _ hj =>
      Dyadic.gap gap (pos _ (A.sub _ hi)) (pos _ (A.sub _ hj))
        (same _ (A.sub _ hi) _ (A.sub _ hj)) (order e _ hi _ hj)⟩
  exact ⟨D,fun _ _ h t => h (g t)⟩

theorem level_indices (A : Series S (β S N) n K)
    (pos : ∀ i ∈ S.M, 0 < a i) (small : L ≤ K) (p : Positive N S)
    {f : Fin m → Fin n} {v : ℤ} (incr : StrictMono f)
    (level : ∀ t, ∀ i ∈ A.part (f t), index forward (a i) = v) :
    ∃ U, ∃ h : U ⊆ S.M, OneBand U a ∧
      ∃ B : Series (S.within U h) (β S N) m L, ∀ ⦃x y⦄, A.record x y → B.record x y := by
  let U := S.M.filter fun i => index forward (a i) = v
  have sub : U ⊆ S.M := filter_subset _ _
  have ins (t : Fin m) : A.part (f t) ⊆ U :=
    fun i hi => mem_filter.mpr ⟨A.sub _ hi,level t _ hi⟩
  let D := thin p A f incr small
  refine ⟨U,sub,?_,⟨D.part,ins,D.full,D.gaps⟩,?_⟩
  · refine ⟨(2:ℝ)^(if forward then v else -v),by positivity,?_⟩
    intro i hi
    have e : Dyadic.idx (a i) = if forward then v else -v := by
      have g := (mem_filter.mp hi).2
      cases forward <;> simp_all only [index,Bool.false_eq_true,if_false,if_true,neg_eq_iff_eq_neg]
    rw [← e]
    exact Dyadic.band (pos _ (sub hi)) rfl
  · intro x y g t
    obtain ⟨i,hi,z⟩ := g (f t)
    exact ⟨i,hi,ins t hi,z.left,z.right,z.ne⟩

end
end Voronoi.Anchors
