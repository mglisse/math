import Voronoi.Arbitrary.Moments

/-!
# Prescribing survivors of a large tie
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

namespace Draw

noncomputable def zeros (T : Finset α) (f : α → Color b) := T.filter (fun i => f i = paint b 0)

def Pattern (T S : Finset α) (role : α → Fin 7) (f : α → Color b) :=
  kept T f = S ∧ ∀ i ∈ S, f i = paint b (role i)

theorem intersect {f : α → Color b} (sub : T ⊆ V) :
    kept V f ∩ T = kept T f := by
  ext i
  simp only [Finset.mem_inter,mem_kept]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨sub h.1,h.2⟩,h.1⟩⟩

theorem Pattern.zeros_eq {f : α → Color b} {role : α → Fin 7} (p : Pattern T S role f) :
    zeros T f = S.filter (fun i => role i = 0) := by
  ext i
  refine ⟨?_,?_⟩
  · intro m
    obtain ⟨hi,q⟩ := mem_filter.mp m
    have e : i ∈ S := p.1 ▸ mem_kept.mpr ⟨hi,0,q⟩
    exact mem_filter.mpr ⟨e,paint_inj ((p.2 _ e).symm.trans q)⟩
  · intro m
    obtain ⟨hi,q⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨kept_sub T f (p.1.symm ▸ hi),(p.2 _ hi).trans (congrArg (paint b) q)⟩

noncomputable def fourth (i : α) (u : Fin 7) := fun j => if j = i then u else (0 : Fin 7)

theorem fourth_self (i : α) (u : Fin 7) : fourth i u i = u := if_pos rfl

theorem fourth_else {j i : α} (e : j ≠ i) (u : Fin 7) : fourth i u j = 0 := if_neg e

theorem Pattern.zeros_fourth {f : α → Color b} {u : Fin 7} (p : Pattern T (insert i S) (fourth i u) f)
    (hi : i ∉ S) (ne : u ≠ 0) : zeros T f = S := by
  rw [p.zeros_eq]
  ext j
  by_cases a : j = i
  · subst j
    simp [fourth_self,hi,ne]
  · simp [fourth_else a,a]

variable [Fintype α]

theorem half (bound : T.card < 2*b) :
    (all α b).card ≤ 2*((all α b).filter (fun f => kept T f = ∅)).card := by
  let C := all α b
  let B := C.filter fun f => ¬ kept T f = ∅
  have sm : B.card ≤ ∑ f ∈ C, (kept T f).card := by
    have g (f) (hf : f ∈ B) : 1 ≤ (kept T f).card :=
      card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_filter.mp hf).2)
    simpa using (Finset.sum_le_sum g).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (show B ⊆ C from filter_subset _ _) (fun _ _ _ => Nat.zero_le _))
  have bd := (Nat.mul_le_mul_right _ sm).trans (first T b)
  have f : 2*B.card ≤ C.card := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < width b by unfold width; omega)
    rw [mul_assoc]
    refine (Nat.mul_le_mul_left 2 bd).trans ?_
    have l : 2*T.card*7 ≤ width b := by unfold width; omega
    exact (le_of_eq (by unfold C; ring :
      2 * (T.card * ((all α b).card * 7)) = C.card * (2*T.card*7))).trans
        (Nat.mul_le_mul_left _ l)
  have eq : (C.filter (fun f => kept T f = ∅)).card + B.card = C.card :=
    Finset.card_filter_add_card_filter_not _
  change C.card ≤ 2*(C.filter fun f => kept T f = ∅).card
  omega

theorem prescribe {P : (α → Color b) → Prop} (bound : T.card < 2*b) (sub : S ⊆ T)
    (role : α → Fin 7) (win : ∀ f, Pattern T S role f → P f) :
    (all α b).card ≤ 2 * ((all α b).filter P).card * (width b)^S.card := by
  let fix (f : α → Color b) (i : α) := if i ∈ S then paint b (role i) else f i
  let pair (f) := (fix f,fun i : S => f i)
  let A := (all α b).filter fun f => kept T f = ∅
  let Y := ((all α b).filter P) ×ˢ (Finset.univ : Finset (S → Color b))
  have map : Set.MapsTo pair A Y := by
    intro f m
    have e := (mem_filter.mp m).2
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,win _ ⟨?_,fun i hi => if_pos hi⟩⟩,
      mem_univ _⟩
    ext i
    by_cases q : i ∈ S
    · exact iff_of_true (mem_kept.mpr ⟨sub q,role i,if_pos q⟩) q
    · refine iff_of_false (fun h => ?_) q
      obtain ⟨a,k⟩ := mem_kept.mp h
      have u : i ∈ kept T f := mem_kept.mpr ⟨a,by simpa only [pair,fix,if_neg q] using k⟩
      simp [e] at u
  have inj : Function.Injective pair := by
    intro f g v
    funext i
    by_cases q : i ∈ S
    · exact congrFun (congrArg Prod.snd v) ⟨i,q⟩
    · simpa only [pair,fix,if_neg q] using congrFun (congrArg Prod.fst v) i
  have h := Finset.card_le_card_of_injOn _ map inj.injOn
  simp only [Y,card_product,card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin] at h
  rw [mul_assoc]
  exact (half bound).trans (Nat.mul_le_mul_left _ h)

end Draw

end Voronoi.Arbitrary
