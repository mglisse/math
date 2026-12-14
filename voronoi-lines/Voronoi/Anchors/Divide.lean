import Voronoi.Anchors.Layer

/-!
# One class for each of the logarithmically many depths
-/

namespace Voronoi.Anchors

open Finset Exponent Exponent.Count Exponent.Spatial Log
open scoped Classical
noncomputable section

variable {E ι α β : Type} [MetricSpace E] {S T U A : Finset E} {x y z : E}
variable {K R : ℝ} {D B h n m t u k r : ℕ}
variable {f : Grid S} {M L : Finset ι} {V : ι → Finset E} {d : ι → ℝ}
variable {p g : ι → E} {i j : ι} {b : Option E}

variable [Nonempty E]
open Tiles

/-- At each split a mark is either assigned to the current node or
lies entirely in one branch. No depth estimate on the net is needed. -/
theorem Tiles.divide (a : Tiles f M V d) (size : M.card < 2^h) :
    ∃ r : ι → ℕ, (∀ i ∈ M, r i < h) ∧
      ∀ k, ∃ g, Layer f (M.filter fun i => r i = k) V d g := by
  induction h generalizing M with
  | zero =>
    have e : M = ∅ := card_eq_zero.mp (by rw [pow_zero] at size; omega)
    subst M
    refine ⟨fun _ => 0,by simp,fun _ => ⟨fun _ => Classical.arbitrary E,?_⟩⟩
    constructor <;> simp
  | succ h ih =>
    rcases M.eq_empty_or_nonempty with e|ne
    · subst M
      refine ⟨fun _ => 0,by simp,fun _ => ⟨fun _ => Classical.arbitrary E,?_⟩⟩
      constructor <;> simp
    have pick : ∀ i ∈ M, ∃ x, x ∈ V i := a.full
    choose! p mem using pick
    obtain ⟨t,z,w⟩ := f.split ne (fun i hi => a.sub _ hi (mem i hi))
    have little (b) : (part f M V d t z b).card < 2^h := by
      have q := a.half mem w b
      rw [pow_succ] at size
      omega
    choose r limit stage using fun b => ih (a.restrict part_sub) (little b)
    let c (i : ι) := f.branch t z (p i)
    let R (i : ι) := if take f V d t z i then 0 else r (c i) i+1
    have own (i) (hi : i ∈ M) (no : ¬take f V d t z i) : i ∈ part f M V d t z (c i) :=
      a.placed hi (mem _ hi) no
    refine ⟨R,?_,?_⟩
    · intro i hi
      unfold R
      split
      · exact Nat.succ_pos _
      exact Nat.succ_lt_succ (limit (c i) i (own i hi (by assumption)))
    rintro (_|k)
    · apply single_layer (a.restrict (filter_subset _ _)) (t:=t) (z:=z)
      intro i hi
      by_contra no
      have e := (mem_filter.mp hi).2
      simp [R,no] at e
    apply combine (t:=t) (z:=z) (c:=c)
    · intro i hi x hx
      obtain ⟨m,e⟩ := mem_filter.mp hi
      refine in_branch (own i m ?_) hx
      intro b
      simp [R,b] at e
    intro b
    have eq : ((M.filter fun i => R i = k+1).filter fun i => c i = b) =
        (part f M V d t z b).filter (fun i => r b i = k) := by
      ext i
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨m,e⟩,rfl⟩
        have no : ¬take f V d t z i := fun b => by simp [R,b] at e
        exact ⟨own i m no,by simpa [R,no] using e⟩
      rintro ⟨m,e⟩
      have p := part_sub m
      have q : c i = b := in_branch m (mem _ p)
      exact ⟨⟨p,by simp [R,(mem_filter.mp m).2.1,q,e]⟩,q⟩
    rw [eq]
    exact stage b k

end
end Voronoi.Anchors
