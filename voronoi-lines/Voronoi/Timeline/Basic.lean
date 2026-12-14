import Mathlib.Tactic

/-!
# An ordered family of sets with repeated edges
-/

namespace Voronoi.Timeline

open Finset
open scoped Classical
noncomputable section

variable {α β ι κ : Type} [Fintype α] [LinearOrder ι] [LinearOrder κ]
variable {H G E F : Finset (α × α)} {A B : α × α → Finset ι}
variable {P : α → Finset ι} {T : Finset ι} {U : Finset κ} {z : ι → κ}
variable {a b d k m n r s t u D X Y Z : ℕ}

/-- A graph that can pay any cost at one of the endpoints of every edge.
An orientation of maximum outdegree D suffices. -/
def Cheap (E : Finset (α × α)) (D : ℕ) : Prop :=
  ∀ p : α → ℕ, ∑ e ∈ E, min (p e.1) (p e.2) ≤ D * ∑ x, p x

/-- Each edge of F occurs once in each of b ordered blocks.
Different edges in a block may occur at different times. -/
def Many (F : Finset (α × α)) (A : α × α → Finset ι) (b : ℕ) : Prop :=
  ∃ x : Fin b → F → ι, (∀ i (e : F), x i e ∈ A e) ∧
    ∀ i j, i < j → ∀ e f, x i e < x j f

/-- The uniform estimate on edges common to disjoint intervals. -/
def Limit (E : Finset (α × α)) (A : α × α → Finset ι) (b D : ℕ) : Prop :=
  ∀ F ⊆ E, Many F A b → Cheap F D

/-- Available times for the edges and for the price events at vertices. -/
def Inside (E : Finset (α × α)) (A : α × α → Finset ι) (T : Finset ι) : Prop :=
  ∀ e ∈ E, A e ⊆ T

def Valid (P : α → Finset ι) (T : Finset ι) : Prop :=
  ∀ x, P x ⊆ T

/-- A repeated occurrence has a price event between it and the preceding
one. Including both endpoints makes this property stable under contraction. -/
def Separated (s p : Finset ι) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → ∃ t ∈ p, i ≤ t ∧ t ≤ j

def Charged (E : Finset (α × α)) (A : α × α → Finset ι) (P : α → Finset ι) : Prop :=
  ∀ e ∈ E, Separated (A e) (P e.1) ∧ Separated (A e) (P e.2)

def mass (E : Finset (α × α)) (A : α × α → Finset ι) := ∑ e ∈ E, (A e).card

def weight (P : α → Finset ι) := ∑ x, (P x).card

/-- A bound for the total number of occurrences. The two coefficients
are kept separate during the induction on the length of the list. -/
def Estimate (b m X Y : ℕ) : Prop :=
  ∀ ⦃α ι : Type⦄ [Fintype α] [LinearOrder ι]
    {E : Finset (α × α)} {A : α × α → Finset ι} {P : α → Finset ι} {T : Finset ι}
    {D : ℕ}, T.card ≤ m → Inside E A T → Valid P T → Limit E A b D →
    Charged E A P → mass E A ≤ X * E.card + Y * D * weight P

theorem Cheap.restrict (c : Cheap E D) (s : F ⊆ E) : Cheap F D :=
  fun p => (sum_le_sum_of_subset s).trans (c p)

omit [Fintype α] in
theorem Many.weaken (a : Many F A b) (s : ∀ e ∈ F, A e ⊆ B e) : Many F B b := by
  obtain ⟨x,m,h⟩ := a
  exact ⟨x,fun i e => s _ e.2 (m i e),h⟩

theorem Limit.sub (l : Limit E A b D) (s : F ⊆ E) (r : ∀ e ∈ F, B e ⊆ A e) :
    Limit F B b D :=
  fun H t m => l H (t.trans s) (m.weaken fun e a => r e (t a))

theorem Separated.sub {s t p : Finset ι} (h : Separated s p) (a : t ⊆ s) :
    Separated t p :=
  fun _ x _ y => h _ (a x) _ (a y)

omit [Fintype α] in
theorem Charged.sub (c : Charged E A P) (s : F ⊆ E) (r : ∀ e ∈ F, B e ⊆ A e) :
    Charged F B P := by
  intro e h
  obtain ⟨l,u⟩ := c e (s h)
  exact ⟨l.sub (r e h),u.sub (r e h)⟩

theorem Estimate.larger (a : Estimate b m X Y) (p : n ≤ m) (q : X ≤ s) (r : Y ≤ t) :
    Estimate b n s t := by
  intro α ι _ _ E A P T D size i v l c
  exact (a (size.trans p) i v l c).trans (Nat.add_le_add (Nat.mul_le_mul_right _ q)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ r)))

end
end Voronoi.Timeline
