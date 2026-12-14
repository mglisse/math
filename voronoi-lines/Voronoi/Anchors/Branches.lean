import Voronoi.Anchors.Grid

/-!
# A split leaving at most half the marks in each branch
-/

namespace Voronoi.Anchors

open Finset Exponent Exponent.Count Exponent.Spatial Log
open scoped Classical
noncomputable section

variable {E ι α β : Type} [MetricSpace E] {S T U A : Finset E} {x y z : E}
variable {K R : ℝ} {D B h n m t u k r : ℕ}
variable {f : Grid S} {M L : Finset ι} {V : ι → Finset E} {d : ι → ℝ}
variable {p g : ι → E} {i j : ι} {b : Option E}

namespace Grid

def branch (f : Grid S) (t : ℕ) (z x : E) : Option E :=
  if f.point t x = z then some (f.point (t-1) x) else none

theorem same {v : ℕ} (h : v < t) (e : f.point v x = f.point v y) :
    f.branch t z x = f.branch t z y := by
  unfold branch
  rw [f.coarser h.le e,f.coarser (show v ≤ t-1 by omega) e]

theorem outside (e : f.branch t z x = f.branch t z y)
    (w : f.point t x ≠ f.point t y) : f.branch t z x = none := by
  unfold branch at *
  split at e <;> split at e <;> simp_all

def Split (f : Grid S) (M : Finset ι) (p : ι → E) (t : ℕ) (z : E) :=
  ∀ b : Option E, 2*(M.filter (fun i => f.branch t z (p i) = b)).card ≤ M.card ∨
    (t = 0 ∧ b = some z)

theorem split (f : Grid S) (ne : M.Nonempty) (sub : ∀ i ∈ M, p i ∈ S) :
    ∃ t z, f.Split M p t z := by
  let C (t : ℕ) (z : E) := M.filter fun i => f.point t (p i) = z
  let P (t : ℕ) := ∃ z, M.card < 2*(C t z).card
  have someScale : ∃ t, P t := by
    obtain ⟨t,c⟩ := f.root
    have := card_pos.mpr ne
    obtain ⟨i,m⟩ := ne
    have e : C t (f.point t (p i)) = M :=
      filter_eq_self.mpr fun j h => c _ (sub _ h) _ (sub _ m)
    refine ⟨t,f.point t (p i),?_⟩
    rw [e]
    omega
  let t := Nat.find someScale
  obtain ⟨z,hz⟩ := Nat.find_spec someScale
  refine ⟨t,z,?_⟩
  rintro (_|b)
  · left
    have e : M.filter (fun i => f.branch t z (p i) = none) =
        M.filter (fun i => ¬f.point t (p i) = z) := by
      ext i
      simp only [mem_filter,branch]
      split <;> simp_all
    rw [e]
    have q := card_filter_add_card_filter_not (s:=M) (fun i => f.point t (p i) = z)
    change M.card < 2*(C t z).card at hz
    unfold C at hz
    omega
  by_cases zero : t = 0
  · by_cases eq : b = z
    · exact .inr ⟨zero,congrArg some eq⟩
    left
    have e : M.filter (fun i => f.branch t z (p i) = some b) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro i _ h
      rw [branch,zero] at h
      split at h
      · simp at h
        exact eq (h.symm.trans (by assumption))
      · contradiction
    rw [e]
    simp
  left
  have sub : M.filter (fun i => f.branch t z (p i) = some b) ⊆ C (t-1) b := by
    intro i hi
    obtain ⟨m,e⟩ := mem_filter.mp hi
    rw [branch] at e
    split at e
    · exact mem_filter.mpr ⟨m,Option.some.inj e⟩
    · contradiction
  have lt : t-1 < Nat.find someScale := by change t-1 < t; omega
  exact (Nat.mul_le_mul_left _ (card_le_card sub)).trans
    (le_of_not_gt (fun e => Nat.find_min someScale lt ⟨b,e⟩))

end Grid

structure Tiles (f : Grid S) (M : Finset ι) (V : ι → Finset E) (d : ι → ℝ) : Prop where
  full : ∀ i ∈ M, (V i).Nonempty
  sub : ∀ i ∈ M, V i ⊆ S
  pad : ∀ i ∈ M, f.Padded (V i) (d i)

namespace Tiles

variable (a : Tiles f M V d)
include a

theorem restrict (s : L ⊆ M) : Tiles f L V d :=
  ⟨fun _ h => a.full _ (s h),fun _ h => a.sub _ (s h),fun _ h => a.pad _ (s h)⟩

/-- At scale t collect the marks meeting the selected cell and large
enough to have their joining subtree reach its level. -/
def take (f : Grid S) (V : ι → Finset E) (d : ι → ℝ) (t : ℕ) (z : E) (i : ι) :=
  f.scale t ≤ 128*d i ∧ ∃ x ∈ V i, f.point t x = z

def part (f : Grid S) (M : Finset ι) (V : ι → Finset E) (d : ι → ℝ) (t : ℕ) (z : E)
    (b : Option E) :=
  M.filter fun i => ¬take f V d t z i ∧ ∀ x ∈ V i, f.branch t z x = b

omit a in
theorem part_sub : part f M V d t z b ⊆ M := filter_subset _ _

omit a in
theorem in_branch (p : i ∈ part f M V d t z b) (h : x ∈ V i) :
    f.branch t z x = b := (mem_filter.mp p).2.2 _ h

theorem placed (p : i ∈ M) (h : x ∈ V i) (no : ¬take f V d t z i) :
    i ∈ part f M V d t z (f.branch t z x) := by
  refine mem_filter.mpr ⟨p,no,?_⟩
  intro y u
  by_cases small : 128*d i < f.scale t
  · obtain ⟨v,l,c⟩ := Grid.single f (a.pad _ p) small
    exact Grid.same l (c y u x h)
  have out (w) (m : w ∈ V i) : f.point t w ≠ z :=
    fun e => no ⟨le_of_not_gt small,w,m,e⟩
  simp [Grid.branch,out _ h,out _ u]

theorem half (e : ∀ i ∈ M, p i ∈ V i) (w : f.Split M p t z) (b : Option E) :
    2*(part f M V d t z b).card ≤ M.card := by
  rcases w b with l|⟨rfl,rfl⟩
  · apply le_trans _ l
    exact Nat.mul_le_mul_left _ (card_le_card fun i hi =>
      mem_filter.mpr ⟨part_sub hi,in_branch hi (e i (part_sub hi))⟩)
  have empty : part f M V d 0 z (some z) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro i hi h
    obtain ⟨u,l,_⟩ := a.pad i hi
    have eq := h.2 (p i) (e i hi)
    rw [Grid.branch] at eq
    split at eq
    · exact h.1 ⟨(f.grow (Nat.zero_le u)).trans l,_,e i hi,by assumption⟩
    · contradiction
  simp [empty]

end Tiles

end
end Voronoi.Anchors
