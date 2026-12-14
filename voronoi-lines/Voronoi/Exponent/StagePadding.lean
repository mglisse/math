import Voronoi.Exponent.StageAppend

/-!
# Sending singleton arrivals to the next stage

A key already isolated at a singleton remains there until level h,
at no further cost. For a pair known to occur at only R keys there
is a direct passage of cost zero through the same tree.
-/

namespace Voronoi.Exponent

open Finset
open scoped Classical

variable {ι α : Type*} {B R L b h : ℕ} {p : Hierarchy ι α B L} {A : Finset ι}

theorem Hierarchy.steady {t d : ℕ} {i : ι} (le : t ≤ d) (one : (p.node t i).card = 1) :
    p.node d i = p.node t i :=
  eq_of_subset_of_card_le (p.nested le i) (one.le.trans
    (card_pos.mpr (show (p.node d i).Nonempty from ⟨_,(p.inside _ _).2⟩)))

namespace Rule

variable (f : Rule p A R) {i : ι}

noncomputable def padded (b h : ℕ) (i : ι) :=
  if (p.node (f.stop b h i) i).card = 1 then h else f.stop b h i

def bill (b h t : ℕ) (i : ι) := t < f.stop b h i ∧ f.paid t i

theorem padded_le (b h : ℕ) (i : ι) : f.padded b h i ≤ h := by
  unfold padded
  split
  · exact le_rfl
  · exact f.depth _ _ _

theorem reached (height : p.S.card ≤ L^h) :
    f.padded b h i = h ↔ (p.node (f.stop b h i) i).card = 1 := by
  constructor
  · intro pass
    unfold padded at pass
    split at pass
    · assumption
    · rw [pass,p.end_size height]
  · intro one
    rw [padded,if_pos one]

theorem record (lt : f.padded b h i < h) :
    f.padded b h i = f.stop b h i ∧ 1 < (p.node (f.stop b h i) i).card := by
  have pos := card_pos.mpr (show (p.node (f.stop b h i) i).Nonempty from
    ⟨_,(p.inside _ _).2⟩)
  by_cases one : (p.node (f.stop b h i) i).card = 1
  · rw [padded,if_pos one] at lt
    omega
  · exact ⟨if_neg one,by omega⟩

theorem cost (b h : ℕ) (i : ι) :
    Count.Step.remaining (f.bill b h) (f.padded b h) 0 i ≤ b := by
  refine le_trans (card_le_card ?_) (f.budget b h i)
  intro t ht
  obtain ⟨_,u,v⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨mem_range.mpr u,v⟩

theorem padded_branches (b h : ℕ) :
    Count.Branches p.traces A (f.padded b h) (f.bill b h) B (R+1) := by
  intro t U
  obtain ⟨C,D,c,d,step⟩ := f.branches (f.stop b h) t U
  refine ⟨insert U C,D,(card_insert_le _ _).trans (Nat.add_le_add_right c _),d,?_⟩
  intro i hi move loc
  rcases lt_or_ge t (f.stop b h i) with active|done
  · rcases step i hi active loc with a|⟨a,g⟩
    · exact .inl (mem_insert_of_mem a)
    · exact .inr ⟨a,active,g⟩
  · have one : (p.node (f.stop b h i) i).card = 1 := by
      by_contra ne
      rw [padded,if_neg ne] at move
      omega
    exact .inl (mem_insert.mpr (.inl
      ((Hierarchy.steady (done.trans (Nat.le_succ t)) one).trans
        ((Hierarchy.steady done one).symm.trans loc))))

noncomputable def stage (b h : ℕ) : Count.Stage p.traces A h B (R+1) b where
  stop := f.padded b h
  paid := f.bill b h
  depth := fun i _ => f.padded_le b h i
  cost := fun i _ => f.cost b h i
  next := f.padded_branches b h

end Rule

namespace Hierarchy

noncomputable def skip (p : Hierarchy ι α B L) (A : Finset ι) (h : ℕ)
    (small : (A.image p.key).card ≤ R) : Count.Stage p.traces A h B R 0 where
  stop _ := h
  paid _ _ := False
  depth _ _ := le_rfl
  cost _ _ := by simp [Count.Step.remaining]
  next := by
    intro t U
    refine ⟨(A.image p.key).image (p.down U),∅,card_image_le.trans small,by simp,?_⟩
    intro i hi _ eq
    change p.node t i = U at eq
    subst U
    exact Or.inl (mem_image_of_mem _ (mem_image_of_mem _ hi))

end Hierarchy
end Voronoi.Exponent
