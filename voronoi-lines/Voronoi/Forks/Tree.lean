import Voronoi.Local.Geography

/-!
# Branching pressure intervals
-/

namespace Voronoi.Forks

open Finset Exponent
open scoped Classical
noncomputable section

variable {ι : Type} {M N : Finset (Finset ι)} {i j k : Finset ι}
variable {Q : Finset ι → ι → R3} {d t : Finset ι → ℝ} {K : ℝ} {n m : ℕ}

/-- Complete binary trees of marks. Height counts edges on a root-to-leaf path. -/
def Deep (K : ℝ) (M : Finset (Finset ι)) (Q : Finset ι → ι → R3) (d t : Finset ι → ℝ) :
    ℕ → Finset ι → Prop
  | 0, i => i ∈ M
  | n+1, i => i ∈ M ∧ ∃ j k, Local.Fork K Q d t i j k ∧
      Deep K M Q d t n j ∧ Deep K M Q d t n k

theorem Deep.mem (h : Deep K M Q d t n i) : i ∈ M := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem Deep.prev (h : Deep K M Q d t (n+1) i) : Deep K M Q d t n i := by
  induction n generalizing i with
  | zero => exact h.mem
  | succ n ih =>
    obtain ⟨m,j,k,f,u,v⟩ := h
    exact ⟨m,j,k,f,ih u,ih v⟩

theorem Deep.lower (h : Deep K M Q d t n i) (e : m ≤ n) : Deep K M Q d t m i := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact h
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le e with rfl|b
    · exact h
    exact ih h.prev (by omega)

/-- A family with no full tree of height n splits into n families with no fork. -/
theorem colors (a : ∀ i ∈ M, ¬ Deep K M Q d t n i) :
    ∃ c : Finset ι → ℕ, (∀ i ∈ M, c i < n) ∧
      ∀ i ∈ M, Deep K M Q d t (c i) i ∧ ¬ Deep K M Q d t (c i+1) i := by
  have e (i) (mi : i ∈ M) : ∃ k, ¬ Deep K M Q d t (k+1) i :=
    ⟨n,fun h => a _ mi h.prev⟩
  let c (i) := if m : i ∈ M then Nat.find (e i m) else 0
  have branch (i) (mi : i ∈ M) : Deep K M Q d t (c i) i := by
    rw [show c i = Nat.find (e i mi) from dif_pos mi]
    generalize u : Nat.find (e i mi) = k
    cases k with
    | zero => exact mi
    | succ k =>
      by_contra v
      have := Nat.find_min' (e i mi) v
      omega
  refine ⟨c,fun i mi => lt_of_not_ge (fun z => a _ mi ((branch _ mi).lower z)),?_⟩
  intro i mi
  refine ⟨branch _ mi,?_⟩
  rw [show c i = Nat.find (e i mi) from dif_pos mi]
  exact Nat.find_spec (e i mi)

def Proper (K : ℝ) (M : Finset (Finset ι)) (Q : Finset ι → ι → R3)
    (d t : Finset ι → ℝ) (c : Finset ι → ℕ) :=
  ∀ i ∈ M, ∀ j ∈ M, ∀ k ∈ M, Local.Fork K Q d t i j k → c i = c j → c i ≠ c k

theorem proper {c : Finset ι → ℕ}
    (b : ∀ i ∈ M, Deep K M Q d t (c i) i ∧ ¬ Deep K M Q d t (c i+1) i) :
    Proper K M Q d t c := by
  intro i mi j mj k mk f r s
  exact (b _ mi).2 ⟨mi,j,k,f,r.symm ▸ (b _ mj).1,s.symm ▸ (b _ mk).1⟩

theorem Proper.free {c : Finset ι → ℕ} (p : Proper K M Q d t c) (u : ℕ) :
    Local.Free K Q d t (M.filter fun i => c i = u) := by
  intro i mi j mj k mk f
  obtain ⟨a,x⟩ := mem_filter.mp mi
  obtain ⟨b,y⟩ := mem_filter.mp mj
  obtain ⟨l,z⟩ := mem_filter.mp mk
  exact p i a j b k l f (x.trans y.symm) (x.trans z.symm)

end
end Voronoi.Forks
