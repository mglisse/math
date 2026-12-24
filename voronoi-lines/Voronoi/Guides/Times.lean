import Voronoi.Guides.Select

/-!
# Two times per relevant subtree, in the order of the observations
-/

namespace Voronoi.Guides

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Rails Precision SpatialTree Portions ShortPairs Tables Beacons Markers
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {a t : Finset S.label → ℝ}
variable {A B : Finset ↥S.M} {i j k l : ↥S.M} {n m h K D : ℕ}
variable {b : ↥S.M → ℕ} {x y z : ↥S.M → S.label} {r : ↥S.M → ℤ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {s u v : ↥S.M → Node f}
variable {U : Finset ((S.label × S.label) × Node f)}
variable {g : Frame R3} {o o' : Bool}
variable {P Q W : Node f} {O : R3} {L : ℝ} {w : Node f → ℕ}

/-- Only use times occupied by an observation. -/
def interval (w : Node f → ℕ) (T : Finset ℕ) (P : Node f) :=
  T ∩ (Node.descendants P).image w

def stops (w : Node f → ℕ) (T : Finset ℕ) (P : Node f) : Finset ℕ :=
  if h : (interval w T P).Nonempty then
    {(interval w T P).min' h,(interval w T P).max' h}
  else ∅

variable {T : Finset ℕ} {a₁ a₂ : ℕ}

theorem inside (h : a₁ ∈ stops w T P) : a₁ ∈ T := by
  unfold stops at h
  split at h
  next v =>
    rw [mem_insert,mem_singleton] at h
    rcases h with e|e
    · exact e.symm ▸ (mem_inter.mp (min'_mem _ v)).1
    exact e.symm ▸ (mem_inter.mp (max'_mem _ v)).1
  simp at h

theorem two (w : Node f → ℕ) (T : Finset ℕ) (P : Node f) : (stops w T P).card ≤ 2 := by
  unfold stops
  split
  · exact (card_insert_le _ _).trans (by rw [card_singleton])
  simp

def divides (A : Finset ℕ) (i j : ℕ) :=
  ∃ t ∈ A, min i j ≤ t ∧ t ≤ max i j

theorem divides.flip {A : Finset ℕ} (d : divides A a₁ a₂) : divides A a₂ a₁ := by
  unfold divides at *
  rwa [min_comm,max_comm]

theorem divides.sub {A B : Finset ℕ} (d : divides A a₁ a₂) (h : A ⊆ B) :
    divides B a₁ a₂ := by
  obtain ⟨t,m,v⟩ := d
  exact ⟨_,h m,v⟩

theorem cut (p : Branches.Traversal w) (a : w P ∈ T) (first : W ≤ P)
    (last : W ≤ Q → W = Q) : divides (stops w T W) (w P) (w Q) := by
  have d : w P ∈ interval w T W :=
    mem_inter.mpr ⟨a,mem_image_of_mem w (Node.member.mpr first)⟩
  have v : (interval w T W).Nonempty := ⟨_,d⟩
  have pair (t) (h : t ∈ interval w T W) : ∃ Z, W ≤ Z ∧ w Z = t := by
    obtain ⟨Z,hZ,e⟩ := mem_image.mp (mem_inter.mp h).2
    exact ⟨Z,Node.member.mp hZ,e⟩
  have g : W ≤ Q → w Q ≤ (interval w T W).min' v := by
    intro l
    obtain ⟨Z,h,e⟩ := pair _ (min'_mem _ v)
    rw [← e,← last l]; exact p.mono h
  rw [stops,dif_pos v]
  rcases le_or_gt (w Q) (w P) with l|l
  · rw [divides,min_eq_right l,max_eq_left l]
    refine ⟨_,mem_insert_self ..,?_,min'_le _ _ d⟩
    by_contra! h
    obtain ⟨Z,z,e⟩ := pair _ (min'_mem _ v)
    exact h.not_ge (g (p.between first ((p.mono z).trans (e.le.trans h.le)) l))
  rw [divides,min_eq_left l.le,max_eq_right l.le]
  refine ⟨_,mem_insert_of_mem (mem_singleton_self _),le_max' _ _ d,?_⟩
  by_contra! h
  obtain ⟨Z,z,e⟩ := pair _ (max'_mem _ v)
  have r := last (p.between z ((p.mono first).trans l.le) (h.le.trans e.ge))
  have l₀ := p.mono first
  rw [r] at l₀
  exact l.not_ge l₀

end
end Voronoi.Guides
