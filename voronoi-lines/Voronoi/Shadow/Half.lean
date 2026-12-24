import Voronoi.Shadow.Tests

/-!
# Sampling a fourth line out of each triple independently of the shadow size
-/

namespace Voronoi.Shadow

open Finset Exponent Exponent.Count Nearest Arbitrary
open scoped Classical
noncomputable section

variable {α : Type} [LinearOrder α] {M U : Finset (Finset α)}
variable {m n d k : ℕ} {S T V : Finset α} {e : α × α}
open Germ
variable [Fintype α] {L : α → Site R3} {X : Finset α → R3} {c : α → Fin 4}

/-- T is a triple, W T one chosen quartet through it. The function W
need not be one to one. -/
def keeps (W : Finset α → Finset α) (f : α → Bool) (T : Finset α) : Prop :=
  ∀ x ∈ W T, f x = decide (x ∈ T)

theorem half (U : Finset (Finset α)) (W : Finset α → Finset α)
    (w : ∀ T ∈ U, (W T).card = 4) :
    ∃ f : α → Bool, U.card ≤ 16 * (U.filter (keeps W f)).card := by
  let C := (univ : Finset (α → Bool))
  let B := fun T f => keeps W f T
  have one (T) (t : T ∈ U) : C.card ≤ (C.filter (B T)).card * 16 := by
    have q := Count.Color.pointwise (fun _ x => decide (x ∈ T)) (W T)
    have eq : C.filter (B T) =
        univ.filter (Count.Color.Agrees (fun _ x => decide (x ∈ T)) (W T)) := by
      ext f
      simp only [C,mem_filter,mem_univ,true_and]
      rfl
    rw [eq]
    rw [w T t,Fintype.card_bool] at q
    convert q using 2
    all_goals first | rfl | solve | congr 2; ext; simp [C]
  obtain ⟨f,_,h⟩ := exists_max_image C (fun g => (U.filter (keeps W g)).card) univ_nonempty
  have all : U.card*C.card ≤ (∑ T ∈ U, (C.filter (B T)).card)*16 := by
    rw [sum_mul]
    exact (sum_const_nat (s:=U) (f:=fun _ => C.card) (fun _ _ => rfl)).ge.trans (sum_le_sum one)
  have sw : ∑ T ∈ U, (C.filter (B T)).card =
      ∑ g ∈ C, (U.filter (keeps W g)).card := by
    have eq := sum_comm (s:=U) (t:=C) (f:=fun T g => if keeps W g T then 1 else (0:ℕ))
    simpa only [sum_boole,Nat.cast_id,B] using eq
  rw [sw] at all
  have bd : ∑ g ∈ C, (U.filter (keeps W g)).card ≤ C.card*(U.filter (keeps W f)).card :=
    (sum_le_sum h).trans_eq (sum_const_nat (fun _ _ => rfl))
  refine ⟨f,Nat.le_of_mul_le_mul_right ?_ (card_pos.mpr (show C.Nonempty from univ_nonempty))⟩
  exact (all.trans (Nat.mul_le_mul_right _ bd)).trans_eq (by ring)

theorem capture (four : ∀ S ∈ M, S.card = 4) :
    ∃ (V : Finset α) (U : Finset (Finset α)), U ⊆ triples M ∧ (triples M).card ≤ 16*U.card ∧
        ∀ T ∈ U, ∃ S ∈ M, V ∩ S = T := by
  have w (T : Finset α) : ∃ S, T ∈ triples M → S ∈ M ∧ T ⊆ S := by
    by_cases h : T ∈ triples M
    · obtain ⟨S,m,q,_⟩ := mem_triples.mp h
      exact ⟨S,fun _ => ⟨m,q⟩⟩
    exact ⟨∅,fun e => (h e).elim⟩
  choose W g using w
  obtain ⟨f,p⟩ := half (triples M) W (fun T t => four _ (g _ t).1)
  refine ⟨univ.filter (fun x => f x = true),_,filter_subset _ _,p,?_⟩
  intro T t
  obtain ⟨m,u⟩ := mem_filter.mp t
  obtain ⟨j,s⟩ := g _ m
  refine ⟨_,j,?_⟩
  ext x
  by_cases a : x ∈ W T
  · simp [u x a,a]
  exact iff_of_false (fun h => a (mem_inter.mp h).2) (fun h => a (s h))

omit [Fintype α] in
theorem inside_pairs (V : Finset α) (U : Finset (Finset α)) :
    (support (U.image (inside V))).card ≤ (support U).card := by
  let f : V × V → α × α := fun e => (↑e.1,↑e.2)
  have inj : Function.Injective f := by
    intro i j h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  apply card_le_card_of_injOn f _ inj.injOn
  intro e h
  obtain ⟨T,mt,t⟩ := mem_biUnion.mp h
  obtain ⟨S,ms,rfl⟩ := mem_image.mp mt
  obtain ⟨p,q,z⟩ := mem_two.mp t
  exact mem_biUnion.mpr ⟨_,ms,mem_two.mpr ⟨inside_mem.mp p,inside_mem.mp q,z⟩⟩

end
end Voronoi.Shadow
