import Voronoi.Endpoint.Abstract

/-!
# Allowing coincident positions away from any fixed pair
-/

namespace Voronoi.Endpoint

open Finset Timeline Rounding Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r L : ℕ} {K : ℝ} {x y : α} {i j l : ι}
variable {g : Grid p} {a : Bool} {e : α × α}
variable {d h b m R : ℕ} {u v w y' : Fork g A} {F G : Plot (Fork g A)}
variable {S' T : Finset (Fork g A)} {z z' : Tag α ι × Tag α ι} {c : Tag α ι}
variable {H : Finset (Tag α ι × Tag α ι)}
open Exponent.Count
variable [Nonempty ι] {G₀ : ℝ} {M : Finset ℕ}

variable [Fintype α] [Fintype ι]

/-- Coordinates need distinguish only the different occurrences of
one pair. Many marks with a common label can share its location. -/
def PairUnique (p : α → ι → E) (A : α × α → Finset ι) : Prop :=
  ∀ ⦃e i j⦄, i ∈ A e → j ∈ A e → ∀ a, p (side a e) i = p (side a e) j → i = j

omit [Nonempty ι] [LinearOrder ι] in
theorem tiny_tag (p : α → ι → E) :
    ∃ t : ι → ℝ, Function.Injective t ∧
      ∀ x i j a b, p x i ≠ p x j → dist (t a) (t b) ≤ dist (p x i) (p x j) := by
  let f (z : α × ι × ι) := dist (p z.1 z.2.1) (p z.1 z.2.2)
  let B := insert 1 ((univ.image f).filter fun r => 0 < r)
  have ne : B.Nonempty := ⟨1,mem_insert_self _ _⟩
  let r := B.min' ne
  have pos : 0 < r := by
    rcases mem_insert.mp (B.min'_mem ne) with h|h
    · exact zero_lt_one.trans_eq h.symm
    · exact (mem_filter.mp h).2
  let k := r / (Fintype.card ι + 1:ℝ)
  have pk : 0 < k := by unfold k; positivity
  let n (i : ι) : ℝ := (Fintype.equivFin ι i).val
  have l (i) : 0 ≤ k*n i := mul_nonneg pk.le (by unfold n; positivity)
  have h (i) : k*n i ≤ r := by
    have d : n i < Fintype.card ι := by unfold n; exact_mod_cast (Fintype.equivFin ι i).isLt
    exact (mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg d.le zero_le_one) pk.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  refine ⟨fun i => k*n i,?_,?_⟩
  · intro i j eq
    have w : n i = n j := mul_left_cancel₀ pk.ne' eq
    exact (Fintype.equivFin ι).injective (Fin.ext (Nat.cast_injective (R:=ℝ) w))
  intro x i j a b d
  apply le_trans _ (B.min'_le _ (mem_insert_of_mem (mem_filter.mpr
    ⟨mem_image.mpr ⟨(x,i,j),mem_univ _,rfl⟩,dist_pos.mpr d⟩)))
  rw [Real.dist_eq]
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (l b)).trans (h a),(sub_le_self _ (l a)).trans (h b)⟩

def tagged (p : α → ι → E) (t : ι → ℝ) (x : α) (a : ι) := (p x a,t a)

variable {t₀ : ι → ℝ}

omit [Nonempty ι] [LinearOrder ι] [Fintype α] [Fintype ι] in
theorem Comparable.tag (k : 1 ≤ K) (cmp : Comparable p A K) (t : ι → ℝ) :
    Comparable (tagged p t) A K := by
  intro x y i j u v
  rw [Prod.dist_eq,Prod.dist_eq]
  exact max_le ((cmp _ _ _ _ u v).trans (mul_le_mul_of_nonneg_left (le_max_left _ _)
    (zero_le_one.trans k))) ((le_mul_of_one_le_left dist_nonneg k).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (zero_le_one.trans k)))

omit [LinearOrder ι] [Fintype α] [Fintype ι] in
theorem Witnessed.forget {R : Annuli b G₀} (k : 1 < G₀)
    (cmp : PairUnique p A)
    (h : ∀ x i j a b, p x i ≠ p x j → dist (t₀ a) (t₀ b) ≤ dist (p x i) (p x j))
    (d : Witnessed (tagged p t₀) A R z) : Witnessed p A R z := by
  obtain ⟨⟨i,u,l⟩,w⟩ := d
  have low (a) : lengthAt p z i a ≤ R.core := (le_max_left _ _).trans (l a)
  refine ⟨⟨i,u,low⟩,?_⟩
  intro n
  obtain ⟨j,v,m⟩ := w n
  have g : R.core < R.lo n := (lt_mul_of_one_lt_left R.core_pos k).trans_le (R.near n)
  refine ⟨j,v,fun a => ?_⟩
  have d := m a
  let x := side a (labels z)
  let f := ref (side a z)
  have w : p x j ≠ p x f := by
    intro eq
    have ne : p x i ≠ p x f := fun y => g.not_ge
      ((m a).1.trans (by rw [← cmp u v a (y.trans eq.symm)]; exact l a))
    have cap := (h _ _ _ j f ne).trans (low a)
    have z₀ : lengthAt (tagged p t₀) z j a ≤ R.core :=
      max_le (by change dist (p x j) (p x f) ≤ _; rw [eq,dist_self]; exact R.core_pos.le) cap
    exact g.not_ge (d.1.trans z₀)
  change max (dist (p x j) (p x f)) (dist (t₀ j) (t₀ f)) ∈ _ at d
  rw [max_eq_left (h _ _ _ j f w)] at d
  exact d

/-- Add a very small time coordinate. For any one recurring pair its
two positions are already different at different times, so an outer
witness keeps its original distance to the reference. -/
theorem paired_of_unique (k0 : 1 ≤ K) (pack : Packing (E × ℝ) (8*K+2) D)
    (o : 1 < G₀) (pk : Packing (E × ℝ) (8*(K*G₀)+2) m)
    (data : PairUnique p A)
    (cmp : Comparable p A K) (b0 : 0 < b) (test : Geometric p A (D*2) b C G₀)
    (size : Fintype.card α ≤ 2^h) (card : Fintype.card ι ≤ 2^h)
    {U : Finset (α × α)} (sub : ∀ e, (A e).Nonempty → e ∈ U)
    (small : Small A) (k2 : k ≤ 2)
    (M : Finset (Finset α)) (full : ∀ S ∈ M, S.card = k+2 ∧ ∃ t, Flow.Complete A S t) :
    M.card ≤ U.card * Grid.cost D (Grid.required m b) C (3*h) := by
  obtain ⟨t,inj,low⟩ := tiny_tag p
  refine paired k0 pack o.le pk (fun _ _ _ e => inj (congrArg Prod.snd e)) (cmp.tag k0 t)
    b0 ?_ size card sub small k2 M full
  exact fun H h R w => test H h R fun z m => (w z m).forget o data low

end
end Voronoi.Endpoint
