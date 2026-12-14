import Voronoi.Germ.Analytic
import Voronoi.Fan

/-!
# Maximal continuing groups and isolated records
-/

namespace Voronoi.Germ

open Finset Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology ContDiff
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

structure Group (L : α → Site R3) (T P : Finset α) (x : R3) : Prop where
  sub : P ⊆ T
  big : 15*T.card < 16*P.card
  follows : Continues L P x
  full : ∀ i ∈ T, i ∉ P → ¬ Continues L (insert i P) x

theorem maximal (h : Fan.LargeGroup L T x) : ∃ P, Group L T P x := by
  obtain ⟨Q,u,v,w⟩ := h
  let A := T.powerset.filter fun P => Continues L P x
  have b : Q ∈ A := mem_filter.mpr ⟨mem_powerset.mpr u,w⟩
  obtain ⟨P,m,l⟩ := A.exists_max_image Finset.card ⟨Q,b⟩
  obtain ⟨s,a⟩ := mem_filter.mp m
  have p := mem_powerset.mp s
  refine ⟨P,p,v.trans_le (Nat.mul_le_mul_left 16 (l Q b)),a,?_⟩
  intro i mi d e
  have f := l (insert i P) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset mi p),e⟩)
  rw [card_insert_of_notMem d] at f
  omega

variable {P : Finset α} [Fintype α]

theorem Group.isolated (h : Group L T P x) (q : Triple L U x)
    (s : U ⊆ P) (m : i ∈ T) (d : i ∉ P) : Isolated (ties L (insert i U)) x := by
  obtain ⟨j,mj⟩ := card_pos.mp (by rw [q.card]; decide : 0 < U.card)
  refine (alternatives q mj i).resolve_left ?_
  intro e
  refine h.full i m d ⟨U,s.trans (subset_insert _ _),q,?_⟩
  filter_upwards [e,h.follows.all s q] with y eq w b
  have f (l) (ml : l ∈ insert i P) : (L l).score y = (L j).score y := by
    rcases mem_insert.mp ml with rfl|u
    · exact (eq b).symm
    · exact w b _ u _ (s mj)
  exact fun a ma c mc => (f a ma).trans (f c mc).symm

omit [Fintype α] in
theorem Group.others (h : Group L T P x) (b : ¬ Continues L T x) :
    0 < (T \ P).card ∧ 16*(T \ P).card < T.card := by
  have a : T ≠ P := fun e => b (e ▸ h.follows)
  have f := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h.sub,Ne.symm a⟩)
  rw [card_sdiff_of_subset h.sub]
  have u := h.big
  omega

end
end Voronoi.Germ
