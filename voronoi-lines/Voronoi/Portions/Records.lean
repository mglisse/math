import Voronoi.Portions.Labels

/-!
# Which reports can pay for many occurrences of a short pair?
-/

namespace Voronoi.Portions

open Finset Heavy
open scoped Classical
noncomputable section

variable {α γ κ ι β : Type} [Fintype α] [Fintype γ] [PartialOrder γ]
variable {A : Finset ι} {U : Finset κ} {s l r : ι → κ} {p : κ → α × α}
variable {x y z : ι → α} {v w : γ} {f : ι → γ} {g : ι → β}
variable {b h D K L M : ℕ}

/-- A record identifies the pair. Different records can identify
the same pair and pay at different sets of nodes. -/
structure Records (A : Finset ι) (U : Finset κ) (p : κ → α × α)
    (x y : ι → α) (s : ι → κ) : Prop where
  cover : ∀ i ∈ A, s i ∈ U
  same : ∀ i ∈ A, edge x y i = p (s i)

def Chain (A : Finset ι) (f : ι → γ) (s : ι → κ) :=
  ∀ i ∈ A, ∀ j ∈ A, s i = s j → f i ≤ f j ∨ f j ≤ f i

def Few (A : Finset ι) (f : ι → γ) (s : ι → κ) (M : ℕ) :=
  ∀ k, (places A f s k).card ≤ M

omit [Fintype γ] [Fintype α] in
theorem Records.paths (a : Records A U p x y s) (c : Chain A f s) :
    Cover (read A f (edge x y)) U p (places A f s) := by
  constructor
  · intro v e l
    obtain ⟨i,m,rfl⟩ := mem_image.mp l
    obtain ⟨h,rfl⟩ := mem_filter.mp m
    exact ⟨_,a.cover i h,seen h _ _,(a.same i h).symm⟩
  · intro k _ v l
    obtain ⟨i,m,rfl⟩ := mem_image.mp l
    obtain ⟨h,rfl⟩ := mem_filter.mp m
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨h,rfl⟩,a.same i h⟩
  intro k _ v l w r
  obtain ⟨i,m,rfl⟩ := mem_image.mp l
  obtain ⟨j,n,rfl⟩ := mem_image.mp r
  obtain ⟨h,d⟩ := mem_filter.mp m
  obtain ⟨g,b⟩ := mem_filter.mp n
  exact c i h j g (d.trans b.symm)

def load (A : Finset ι) (f : ι → γ) (x y z : ι → α) (v : γ) :=
  (read A f (edge x z) v).card + (read A f (edge y z) v).card

omit [Fintype α] [PartialOrder γ] in
theorem long (l₀ : Records A U p x z l) (r₀ : Records A U p y z r)
    (lc : Few A f l M) (rc : Few A f r M) :
    ∑ v, load A f x y z v ≤ 2*M*U.card := by
  simp only [load,sum_add_distrib]
  exact (Nat.add_le_add (charge (T:=univ) l₀.cover l₀.same (fun k _ => lc k))
    (charge (T:=univ) r₀.cover r₀.same (fun k _ => rc k))).trans_eq (by ring)

theorem edges (τ : Forest γ) (size : Fintype.card γ ≤ 2^h)
    (a : Records A U p x y s) (c : Chain A f s)
    (k : Test (read A f (edge x y)) b D) (z : ι → α) :
    ∑ v, (read A f (edge x y) v).card ≤
      cost b h * (U.card + D * ∑ v, load A f x y z v) :=
  (count τ size k (ends A f x y) (a.paths c)).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (sum_le_sum fun v _ => paid A f x y z v)) _))

end
end Voronoi.Portions
