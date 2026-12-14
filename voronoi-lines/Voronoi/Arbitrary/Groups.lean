import Voronoi.Arbitrary.Lines

/-!
# Repeated labels, equal feet and mixed centers
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

def Common (L : α → Site R3) (T : Finset α) (x : R3) :=
  ∀ i ∈ T, ∀ j ∈ T, (L i).foot x = (L j).foot x

theorem Common.equal (h : Common L T x) : x ∈ ties L T := by
  intro i hi j hj
  rw [← (L i).power,← (L j).power,h i hi j hj]

theorem Common.mono (h : Common L T x) (sub : S ⊆ T) : Common L S x :=
  fun i a j b => h i (sub a) j (sub b)

theorem other_foot (h : ¬ Common L T x) (i : α) :
    ∃ j ∈ T, (L i).foot x ≠ (L j).foot x := by
  by_contra! e
  exact h (fun j hj k hk => (e j hj).symm.trans (e k hk))

structure Coincide (L : α → Site R3) (T : Finset α) (x : R3) (i j : α) : Prop where
  left : i ∈ T
  right : j ∈ T
  ne : i ≠ j
  eq : (L i).foot x = (L j).foot x

noncomputable def repeats (L : α → Site R3) (T : Finset α) (x : R3) :=
  T \ singles L T x

theorem repeat_sub : repeats L T x ⊆ T := sdiff_subset

theorem repeat_mem : i ∈ repeats L T x ↔ ∃ j, Coincide L T x i j := by
  constructor
  · intro h
    obtain ⟨a,b⟩ := mem_sdiff.mp h
    have e : ¬ Alone L T x i := fun m => b (mem_filter.mpr ⟨a,m⟩)
    unfold Alone at e
    push Not at e
    obtain ⟨j,hj,d,g⟩ := e
    exact ⟨j,a,hj,d,g⟩
  · rintro ⟨j,a,b,c,d⟩
    exact mem_sdiff.mpr ⟨a,fun g => (mem_filter.mp g).2 j b c d⟩

theorem repeat_single (L : α → Site R3) (T : Finset α) (x : R3) :
    (repeats L T x).card + (singles L T x).card = T.card :=
  card_sdiff_add_card_eq_card singles_sub

theorem repeat_exists : (repeats L T x).Nonempty ↔ ¬ Separate L T x := by
  refine ⟨fun ⟨i,m⟩ g => ?_,fun h => ?_⟩
  · obtain ⟨j,e⟩ := repeat_mem.mp m
    exact g i e.left j e.right e.ne e.eq
  · by_contra g
    exact h fun i hi j hj d e => g ⟨i,repeat_mem.mpr ⟨j,hi,hj,d,e⟩⟩

theorem Common.repeated (h : Common L T x) (size : 2 ≤ T.card) :
    repeats L T x = T := by
  apply Finset.Subset.antisymm repeat_sub
  intro i hi
  have p := card_erase_of_mem hi
  obtain ⟨j,g⟩ := card_pos.mp (show 0 < (T.erase i).card by omega)
  obtain ⟨d,a⟩ := mem_erase.mp g
  exact repeat_mem.mpr ⟨j,hi,a,d.symm,h i hi j a⟩

variable [Fintype α]

noncomputable def repeated (L : α → Site R3) (x : R3) := repeats L (winners L x) x

noncomputable def loadAt (L : α → Site R3) (x : R3) := (repeated L x).card

def ZeroTie (L : α → Site R3) (x : R3) :=
  2 ≤ mult L x ∧ ∃ i ∈ winners L x, (L i).foot x = x

def Mixed (L : α → Site R3) (x : R3) :=
  ¬ Common L (winners L x) x ∧ (repeated L x).Nonempty

def Mark (L : α → Site R3) (x : R3) := ZeroTie L x ∨ Mixed L x

theorem ZeroTie.on (h : ZeroTie L x) (hi : i ∈ winners L x) : (L i).foot x = x := by
  obtain ⟨j,m,e⟩ := h.2
  exact on_of_tie e ((exact_winners _ _).tie m hi)

theorem ZeroTie.common (h : ZeroTie L x) : Common L (winners L x) x :=
  fun _ a _ b => (h.on a).trans (h.on b).symm

theorem ZeroTie.count (h : ZeroTie L x) : loadAt L x = mult L x := by
  unfold loadAt repeated
  rw [h.common.repeated h.1]
  rfl

theorem Mark.positive (h : Mark L x) : 0 < loadAt L x := by
  rcases h with z|m
  · rw [z.count]
    exact lt_of_lt_of_le (by decide) z.1
  · exact card_pos.mpr m.2

theorem Mixed.positive (h : Mixed L x) (hi : i ∈ winners L x) : (L i).residual x ≠ 0 := by
  intro e
  have g {j} (m : j ∈ winners L x) := same_zero (exact_winners _ _).tied hi e m
  exact h.1 fun _ a _ b => (g a).trans (g b).symm

end Voronoi.Arbitrary
