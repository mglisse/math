import Voronoi.ContactOrder.Compare

/-!
# Indexing the marks and padding the unused entries
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r u v : ℝ}

/-- Keep the same set of possible times on restricting to one group.
An unused time has no labels and no pairs. -/
abbrev Time (S : Sample R3 χ) := Fin (S.n^4+1)
def mark (S : Sample R3 χ) (t : Time S) :=
  if h : t.val < S.M.card then (S.M.equivFin.symm ⟨t.val,h⟩).val else ∅
def pairs (S : Sample R3 χ) (e : S.label × S.label) :=
  univ.filter fun t : Time S => e ∈ two (mark S t)

variable {a c : Time S}

theorem mem_of (p : x ∈ mark S a) : mark S a ∈ S.M := by
  unfold mark at p ⊢
  split
  · exact Subtype.property _
  · rename_i h
    rw [dif_neg h] at p
    contradiction

theorem time_eq (p : x ∈ mark S a) (e : mark S a = mark S c) : a = c := by
  have r : x ∈ mark S c := e ▸ p
  have valid (t : Time S) (m : x ∈ mark S t) : t.val < S.M.card := by
    by_contra v
    rw [mark,dif_neg v] at m
    contradiction
  rw [mark,dif_pos (valid a p),mark,dif_pos (valid c r)] at e
  exact Fin.ext (congrArg (@Fin.val S.M.card) (S.M.equivFin.symm.injective (Subtype.ext e)))

theorem mem_pairs {e : S.label × S.label} :
    a ∈ pairs S e ↔ e ∈ two (mark S a) := by simp [pairs]

theorem real_pair {e : S.label × S.label} (p : a ∈ pairs S e) : mark S a ∈ S.M :=
  mem_of (mem_two.mp (mem_pairs.mp p)).1

theorem hit (p : a ∈ pairs S (x,y) ∨ a ∈ pairs S (y,x)) : S.Hit (mark S a) x y := by
  rcases p with p|p
  · exact Sample.hit (mem_occurrences.mpr ⟨real_pair p,mem_pairs.mp p⟩)
  · exact (Sample.hit (mem_occurrences.mpr ⟨real_pair p,mem_pairs.mp p⟩)).symm

theorem small (S : Sample R3 χ) : Rounding.Small (pairs S) := by
  intro x t
  by_cases u : x ∈ mark S t
  · exact (card_le_card (fun _ h => (hit (mem_filter.mp h).2).right)).trans (S.cap _ (mem_of u))
  · have zero : ∀ y, ¬(t ∈ pairs S (x,y) ∨ t ∈ pairs S (y,x)) :=
      fun _ h => u (hit h).left
    simp [Rounding.crowd,zero]

theorem full (a : i ∈ S.M) : i.card = S.k+2 ∧ ∃ t, Rounding.Flow.Complete (pairs S) i t := by
  let z : S.M := ⟨i,a⟩
  let t : Time S := ⟨(S.M.equivFin z).val,Nat.lt_succ_of_le ((S.M.equivFin z).isLt.le.trans S.size)⟩
  have eq : mark S t = i := by
    rw [mark,dif_pos (show t.val < S.M.card from (S.M.equivFin z).isLt)]
    exact congrArg Subtype.val (S.M.equivFin.symm_apply_apply z)
  refine ⟨S.s.size i a,t,?_⟩
  intro x hx y hy d
  rw [mem_pairs,mem_pairs,eq]
  rcases lt_or_gt_of_ne d with l|l
  · exact .inl (mem_two.mpr ⟨hx,hy,l⟩)
  · exact .inr (mem_two.mpr ⟨hy,hx,l⟩)

theorem supported (S : Sample R3 χ) (e : S.label × S.label)
    (t : (pairs S e).Nonempty) : e ∈ support S.M := by
  obtain ⟨a,h⟩ := t
  exact mem_biUnion.mpr ⟨_,real_pair h,mem_pairs.mp h⟩

/-- Dummy positions outside the domain of a label are arbitrary. -/
def position (S : Sample R3 χ) (x : S.label) (a : Time S) : Data :=
  if x ∈ mark S a then point S x (mark S a)
  else 0

theorem pos_eq (p : x ∈ mark S a) : position S x a = point S x (mark S a) :=
  if_pos p

theorem unique (S : Sample R3 χ) (p : band S) : Endpoint.PairUnique (position S) (pairs S) := by
  rintro ⟨x,y⟩ a c u v f
  have g : S.Hit (mark S a) x y := hit (.inl u)
  have h : S.Hit (mark S c) x y := hit (.inl v)
  intro w
  refine time_eq g.left ?_
  cases f
  · change position S x a = position S x c at w
    rw [pos_eq g.left,pos_eq h.left] at w
    exact point_inj g h p w
  change position S y a = position S y c at w
  rw [pos_eq g.right,pos_eq h.right] at w
  exact point_inj g.symm h.symm p w

theorem comparable (p : band S) : Endpoint.Comparable (position S) (pairs S) 3 := by
  intro x y a c u v
  have g := hit u
  have f := hit v
  rw [pos_eq g.left,pos_eq g.right,pos_eq f.left,pos_eq f.right]
  exact compare g f p

end
end Voronoi.ContactOrder
