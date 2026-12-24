import Voronoi.Synchrony.Choices

/-!
# Compressing two lists of alternating proposals

Take the index of the dyadic block between each proposal and the
next one on its own list. Equal neighboring indices give immediate
agreement. Otherwise the new sequence first decreases and then
increases. The longer half gives alternating proposals again.
-/

namespace Voronoi.Agreement

open Finset Repetition Synchrony
open scoped Classical
noncomputable section

variable {a b c d i j k l m n p q r s t h M : ℕ} {A B : Finset ℕ}

def length : ℕ → ℕ
  | 0 => 3
  | r+1 => 2 * length r + 3

theorem length_pos (r : ℕ) : 0 < length r := by
  cases r <;> simp [length]

theorem length_odd (r : ℕ) : length r % 2 = 1 := by
  cases r <;> simp [length, Nat.add_mod]

/-- Index of a strict two-step increase. -/
def next (f : ℕ → ℕ) (i : ℕ) := index (f i) (f (i+2))

def Rising (n : ℕ) (f : ℕ → ℕ) := ∀ i j, i < j → j < n → f i < f j

def Alternate (n : ℕ) (A B : Finset ℕ) (f : ℕ → ℕ) :=
  ∀ i < n, f i ∈ if i % 2 = 0 then A else B

def indices (A : Finset ℕ) := A.biUnion fun i => A.image (index i)

theorem index_mem (x : i ∈ A) (y : j ∈ A) : index i j ∈ indices A :=
  mem_biUnion.mpr ⟨i,x,mem_image_of_mem _ y⟩

theorem Alternate.next_mem {f : ℕ → ℕ} (a : Alternate n A B f) :
    Alternate (n-2) (indices A) (indices B) (next f) := by
  intro i h
  have x := a i (by omega)
  have y := a (i+2) (by omega)
  by_cases q : i%2 = 0
  · have g : (i+2)%2 = 0 := by omega
    rw [if_pos q] at x ⊢
    rw [if_pos g] at y
    exact index_mem x y
  have g : (i+2)%2 ≠ 0 := by omega
  rw [if_neg q] at x ⊢
  rw [if_neg g] at y
  exact index_mem x y

theorem no_peak (u : a < b) (v : b < c) (w : c < d) {e : ℕ} (p : d < e) :
    index b d ≤ max (index a c) (index c e) := by
  by_contra! h
  have x := (divides (u.trans v)).same u.le v.le (le_refl _)
  have y := (divides (w.trans p)).same w.le p.le (le_refl _)
  apply (divides (v.trans w)).ne le_rfl
  have r := same_block (show b/2^(index a c+1) = c/2^(index a c+1) from
    x.symm.trans (divides (u.trans v)).1) (show index a c + 1 ≤ index b d by omega)
  exact r.trans (same_block (show c/2^(index c e+1) = d/2^(index c e+1) from y)
    (show index c e + 1 ≤ index b d by omega))

theorem valley {f : ℕ → ℕ} (a : Rising n f) (s : i+4 < n) :
    next f (i+1) ≤ max (next f i) (next f (i+2)) :=
  no_peak (a i (i+1) (by omega) (by omega)) (a _ (i+2) (by omega) (by omega))
    (a _ (i+3) (by omega) (by omega)) (a _ (i+4) (by omega) s)

theorem climb {f : ℕ → ℕ} (p : ∀ i, i+2 < n → f (i+1) ≤ max (f i) (f (i+2)))
    (e : ∀ i, i+1 < n → f i ≠ f (i+1)) (h : f i < f (i+1)) (q : i ≤ j) (u : j+1 < n) :
    f j < f (j+1) := by
  induction j, q using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    have := ih (by omega)
    have := p j u
    have eq : f (j+1) ≠ f (j+2) := e (j+1) u
    change f (j+1) < f (j+2)
    omega

theorem increasing {f : ℕ → ℕ} (p : ∀ i, i+1 < n → f i < f (i+1)) :
    Rising n f := by
  intro i j h l
  induction j, h using Nat.le_induction with
  | base => exact p i l
  | succ j _ ih => exact (ih (by omega)).trans (p j l)

/-- With no immediate match, reverse the first block or keep the last. -/
theorem sublist {f : ℕ → ℕ} (n : ℕ) (o : n%2 = 1)
    (p : ∀ i, i+2 < 2*n+1 → f (i+1) ≤ max (f i) (f (i+2)))
    (e : ∀ i, i+1 < 2*n+1 → f i ≠ f (i+1)) :
    ∃ g : ℕ → ℕ, Rising n (fun i => f (g i)) ∧ ∀ i < n, g i < 2*n+1 ∧ g i%2 = i%2 := by
  by_cases h : ∃ t < n, f t < f (t+1)
  · obtain ⟨t,a,y⟩ := h
    refine ⟨fun i => n+1+i, increasing ?_,fun i h => by dsimp; omega⟩
    intro i hi
    exact climb p e y (j:=n+1+i) (by omega) (by omega)
  push Not at h
  refine ⟨fun i => n-1-i, increasing ?_,fun i h => by dsimp; omega⟩
  intro i hi
  let j := n-1-(i+1)
  have := h j (by unfold j; omega)
  have := e j (by unfold j; omega)
  have x : n-1-i = j+1 := by unfold j; omega
  dsimp only
  rw [x]
  change f (j+1) < f j
  omega


end
end Voronoi.Agreement
