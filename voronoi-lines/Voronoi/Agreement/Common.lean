import Voronoi.Agreement.Alternate

/-!
# An iterated logarithm for a common cut in two lists
-/

namespace Voronoi.Agreement

open Finset Repetition Synchrony
open scoped Classical
noncomputable section

variable {a b c d i j k l m n p q r s t h M : ℕ} {A B : Finset ℕ}

variable {f : ℕ → ℕ}

/-- The two sides compute their answers independently. -/
def cuts : ℕ → ℕ → Finset ℕ → Finset ℕ
  | 0, M, A => A.biUnion (fun _ => range (M+1))
  | r+1, M, A => A ∪ A.biUnion fun a =>
      (cuts r (bits M) (indices A)).biUnion fun i => boundaries i (row i a)

theorem own (h : i ∈ A) (q : i ≤ M) (r : ℕ) : i ∈ cuts r M A := by
  cases r with
  | zero => exact mem_biUnion.mpr ⟨i,h,mem_range.mpr (by omega)⟩
  | succ r => exact mem_union_left _ h

theorem promote (a : i ∈ A) (p : k ∈ cuts r (bits M) (indices A))
    (q : t ∈ boundaries k (row k i)) : t ∈ cuts (r+1) M A :=
  mem_union_right _ (mem_biUnion.mpr ⟨i,a,mem_biUnion.mpr ⟨k,p,q⟩⟩)

theorem opposite (a : Alternate n A B f) (s : i+1 < n) :
    (f i ∈ A ∧ f (i+1) ∈ B) ∨ (f i ∈ B ∧ f (i+1) ∈ A) := by
  have x := a i (by omega)
  have y := a (i+1) s
  split at x <;> split at y <;> first | exact Or.inl ⟨x,y⟩ | exact Or.inr ⟨x,y⟩ | omega

def Agreed (n : ℕ) (f : ℕ → ℕ) (A B : Finset ℕ) :=
  ∃ k ∈ A, k ∈ B ∧ ∃ i < n, ∃ j < n, f i ≤ k ∧ k ≤ f j

theorem next_bound (z : Rising n f) (v : ∀ i < n, f i ≤ M) (u : i < n-2) :
    next f i ≤ bits M :=
  ((divides (z i (i+2) (by omega) (by omega))).before
    ((v _ (by omega)).trans_lt (bits_large _)) (z _ _ (by omega) (by omega))).le

theorem reduce (z : Rising n f) (v : ∀ i < n, f i ≤ M) (a : Alternate n A B f)
    (r : ℕ)
    (ih : ∀ g, Rising (length r) g → (∀ i < length r, g i ≤ bits M) →
      Alternate (length r) (indices A) (indices B) g →
      Agreed (length r) g (cuts r (bits M) (indices A)) (cuts r (bits M) (indices B)))
    (e : n = length (r+1)) :
    Agreed (n-2) (next f) (cuts r (bits M) (indices A)) (cuts r (bits M) (indices B)) := by
  by_cases h : ∃ i, i+1 < n-2 ∧ next f i = next f (i+1)
  · obtain ⟨i,s,x⟩ := h
    have d := next_bound z v (i:=i) (by omega)
    have m : next f i ∈ indices A ∧ next f i ∈ indices B := by
      rcases opposite a.next_mem s with ⟨y,w⟩|⟨y,w⟩
      · exact ⟨y,x.symm ▸ w⟩
      exact ⟨x.symm ▸ w,y⟩
    exact ⟨_,own m.1 d r,own m.2 d r,i,by omega,i,by omega,le_rfl,le_rfl⟩
  rw [length] at e
  push Not at h
  obtain ⟨g,b,y⟩ := sublist (f:=next f) (length r) (length_odd _)
    (fun i l => valley z (by omega)) (fun i l => h i (by omega))
  have small : ∀ i < length r, g i < n-2 := fun i l => by have := y i l; omega
  have alt : Alternate (length r) (indices A) (indices B) (fun i => next f (g i)) := by
    intro i l
    have x := a.next_mem _ (small i l)
    rw [(y i l).2] at x
    exact x
  obtain ⟨k,hx,hy,i,l,j,m,lo,hi⟩ := ih _ b (fun i o => next_bound z v (small i o)) alt
  exact ⟨k,hx,hy,_,small i l,_,small j m,lo,hi⟩

theorem carry (z : Rising n f) (a : Alternate n A B f)
    (h : Agreed (n-2) (next f) (cuts r (bits M) (indices A)) (cuts r (bits M) (indices B))) :
    Agreed n f (cuts (r+1) M A) (cuts (r+1) M B) := by
  obtain ⟨k,x,y,i,l,j,m,b,c⟩ := h
  have u := divides (z i (i+2) (by omega) (by omega))
  have p := u.same (b:=f (i+1)) (z _ _ (by omega) (by omega)).le
    (z _ _ (by omega) (by omega)).le b
  let d := n-1
  have top : d < n := by unfold d; omega
  have mono : ∀ t < n, ∀ b < n, t ≤ b → f t ≤ f b := by
    intro t _ b l q
    rcases q.eq_or_lt with rfl|q
    · exact le_rfl
    exact (z _ _ q l).le
  have diff : f 0/2^k ≠ f d/2^k := by
    intro e
    apply (divides (z j (j+2) (by omega) (by omega))).ne c
    exact le_antisymm (Nat.div_le_div_right (z _ _ (by omega) (by omega)).le)
      ((Nat.div_le_div_right (mono _ (by omega) d top (by unfold d; omega))).trans
        (e.ge.trans (Nat.div_le_div_right (mono _ (by omega) _ (by omega) (by omega)))))
  obtain ⟨t,s,w,v⟩ := separate diff (mono 0 (by omega) i (by omega) (by omega))
    (mono _ (by omega) d top (by unfold d; omega))
  have s' : t ∈ boundaries k (row k (f (i+1))) := p ▸ s
  rcases opposite (i:=i) a (by omega) with ⟨g,h⟩|⟨g,h⟩
  · exact ⟨t,promote g x s,promote h y s',0,by omega,d,top,w.le,v⟩
  exact ⟨t,promote h x s',promote g y s,0,by omega,d,top,w.le,v⟩

theorem agree (z : Rising (length r) f) (v : ∀ i < length r, f i ≤ M)
    (a : Alternate (length r) A B f) :
    Agreed (length r) f (cuts r M A) (cuts r M B) := by
  induction r generalizing M f A B with
  | zero =>
    have u : f 0 ∈ A := a 0 (by decide)
    have w : f 1 ∈ B := a 1 (by decide)
    exact ⟨_,own u (v 0 (by decide)) 0,mem_biUnion.mpr ⟨_,w,
      mem_range.mpr (Nat.lt_succ_of_le (v _ (by decide)))⟩,0,by decide,0,by decide,
      le_rfl,le_rfl⟩
  | succ r ih => exact carry z a (reduce z v a r (fun _ => ih) rfl)

end
end Voronoi.Agreement
