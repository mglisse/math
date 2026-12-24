import Voronoi.Joint.Forest

/-!
# Recovering time ranges from separated annuli
-/

namespace Voronoi.Joint

open Finset Timeline Endpoint Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h : ℕ}
variable {u : ι → ℕ} {i j w : ι}

open Exponent.Count
variable {A : γ × γ → Finset ι} {p : γ → ι → ℝ}
variable {z : Tag γ ι × Tag γ ι} {e : γ × γ} {H : Finset (Tag γ ι × Tag γ ι)}
variable {R : Annuli (b+1) 100}

def Matches [Fintype ι] (u : ι → ℕ) (p : γ → ι → ℝ) (A : γ × γ → Finset ι) :=
  ∀ e, ∀ i ∈ A e, ∀ j ∈ A e, i ≠ j → ∀ a,
    dist (p (side a e) i) (p (side a e) j) ∈ Set.Icc (step ι (min (u i) (u j))/2)
      (2 * step ι (min (u i) (u j)))

def Window (R : Annuli (b+1) 100) (k : Fin (b+1)) (v : ℝ) :=
  R.lo k ≤ 3 * v ∧ v ≤ 3 * R.hi k

theorem window_lt {a c : Fin (b+1)} {v w : ℝ} (l : a < c)
    (x : Window R a v) (y : Window R c w) : v < w := by
  linarith only [x.2,y.1,R.gaps l,R.lo_pos a,R.valid a]

variable [Fintype ι]

theorem time_lt {a c : Fin (b+1)} (l : a < c)
    (x : Window R a (step ι s)) (y : Window R c (step ι t)) : t < s := by
  by_contra! h
  exact (window_lt l x y).not_ge (smaller ι h)

theorem matches_comparable (m : Matches u p A)
    (apart : ∀ x y, (A (x,y)).Nonempty → A (y,x) = ∅) : Comparable p A 4 := by
  have cmp (e) (i) (x : i ∈ A e) (j) (y : j ∈ A e) (a c) :
      dist (p (side a e) i) (p (side a e) j) ≤ 4 * dist (p (side c e) i) (p (side c e) j) := by
    by_cases h : i = j
    · simp [h]
    linarith only [(m e i x j y h a).2,(m e i x j y h c).1]
  rintro x y i j (r|r) (s|s)
  · exact cmp _ _ r _ s false true
  · rw [apart _ _ ⟨i,r⟩] at s
    exact (notMem_empty _ s).elim
  · rw [apart _ _ ⟨i,r⟩] at s
    exact (notMem_empty _ s).elim
  · exact cmp _ _ r _ s true false

variable [Nonempty ι]

theorem locate (m : Matches u p A) (ii : i ∈ A (labels z)) (jj : j ∈ A (labels z))
    (core : ∀ a, lengthAt p z j a ≤ R.core) {k : Fin (b+1)}
    (obs : ∀ a, lengthAt p z i a ∈ Set.Icc (R.lo k) (R.hi k)) :
    Window R k (step ι (min (u i) (u j))) ∧
    ∀ a, lengthAt p z i a ≤ 10 * step ι (min (u i) (u j)) := by
  have ne : i ≠ j := by
    rintro rfl
    linarith only [core false,(obs false).1,R.near k,R.core_pos]
  have range (a : Bool) :
      R.lo k ≤ 3 * step ι (min (u i) (u j)) ∧ step ι (min (u i) (u j)) ≤ 3 * R.hi k ∧
      lengthAt p z i a ≤ 10 * step ι (min (u i) (u j)) := by
    let x := p (side a (labels z))
    let w := ref (side a z)
    have h : dist (x j) (x w) ≤ R.core := core a
    have d : dist (x i) (x w) ∈ Set.Icc (R.lo k) (R.hi k) := obs a
    have l : dist (x i) (x j) ∈ Set.Icc (step ι (min (u i) (u j))/2)
        (2 * step ι (min (u i) (u j))) := m _ _ ii _ jj ne a
    change _ ∧ _ ∧ dist (x i) (x w) ≤ _
    refine ⟨?_,?_,?_⟩ <;> linarith only [h,d.1,d.2,l.1,l.2,R.near k,R.core_pos,
      dist_triangle (x i) (x j) (x w),dist_triangle_right (x i) (x j) (x w)]
  exact ⟨⟨(range false).1,(range false).2.1⟩,fun a => (range a).2.2⟩

end
end Voronoi.Joint
