import Voronoi.Runs.Local
import Voronoi.Repetition.Growth

/-!
# Counting records by what can be recovered from them
-/

namespace Voronoi.Tickets

open Finset Timeline Repetition Runs
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p : ι → τ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {g : ι → γ} {w : ι → δ}
variable {b n D K L h m : ℕ}

/-- On a set of marks, the value of f determines the value of g. -/
def Knows (I : Finset ι) (f : ι → β) (g : ι → γ) : Prop :=
  ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → f i = f j → g i = g j

theorem Knows.trans (a : Knows I f g) (c : Knows I g w) : Knows I f w :=
  fun _ x _ y eq => c x y (a x y eq)

theorem Knows.sub (a : Knows I f g) (s : J ⊆ I) : Knows J f g :=
  fun _ x _ y => a (s x) (s y)

theorem Knows.join (a : Knows I f g) (c : Knows I f w) :
    Knows I f (fun i => (g i,w i)) :=
  fun _ x _ y eq => Prod.ext (a x y eq) (c x y eq)

theorem Knows.card [DecidableEq β] [DecidableEq γ] (a : Knows I f g) : (I.image g).card ≤ (I.image f).card := by
  rcases I.eq_empty_or_nonempty with l|⟨t,_⟩
  · simp [l]
  have z (y : β) : ∃ v, ∀ i ∈ I, f i = y → g i = v := by
    by_cases h : y ∈ I.image f
    · obtain ⟨j,x,rfl⟩ := mem_image.mp h
      exact ⟨_,fun _ m => a m x⟩
    exact ⟨g t,fun i x q => (h (mem_image.mpr ⟨i,x,q⟩)).elim⟩
  choose r u using z
  exact (card_le_card (show I.image g ⊆ (I.image f).image r by
    intro x h
    obtain ⟨i,y,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨_,mem_image_of_mem f y,(u _ i y rfl).symm⟩)).trans card_image_le

theorem choices [DecidableEq β] [DecidableEq γ] (A : β → Finset γ) (sz : ∀ x ∈ I.image f, (A x).card ≤ K)
    (get : ∀ i ∈ I, g i ∈ A (f i)) : (I.image g).card ≤ (I.image f).card * K := by
  have s : I.image g ⊆ (I.image f).biUnion A := by
    intro x h
    obtain ⟨i,l,rfl⟩ := mem_image.mp h
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ l,get i l⟩
  exact (card_le_card s).trans (card_biUnion_le.trans
    ((sum_le_sum sz).trans_eq (by simp)))

def cl (I : Finset ι) (f : ι → β) (x : β) := I.filter fun i => f i = x

@[simp] theorem mem_cl {x : β} : i ∈ cl I f x ↔ i ∈ I ∧ f i = x := mem_filter

theorem self (f : ι → β) (a : i ∈ I) : i ∈ cl I f (f i) := mem_cl.mpr ⟨a,rfl⟩

theorem cl_image [DecidableEq β] {x : β} (m : x ∈ I.image f) : (cl I f x).Nonempty := by
  obtain ⟨i,a,rfl⟩ := mem_image.mp m
  exact ⟨_,self f a⟩

/-- Count a pair of keys by fixing the first one. -/
theorem sum_classes [DecidableEq β] [DecidableEq γ] (I : Finset ι) (f : ι → β) (g : ι → γ) :
    ∑ x ∈ I.image f, ((cl I f x).image g).card =
      (I.image fun i => (f i,g i)).card := by
  rw [card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=I.image f)
    (by rintro _ m; obtain ⟨i,u,rfl⟩ := mem_image.mp m; exact mem_image_of_mem _ u)]
  refine sum_congr rfl fun x _ => ?_
  have eq : ((I.image fun i => (f i,g i)).filter fun a => a.1 = x) =
      ((cl I f x).image g).image (Prod.mk x) := by
    ext ⟨a,b⟩
    simp only [mem_filter,mem_image,Prod.mk.injEq,mem_cl]
    grind
  rw [eq,card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]

theorem pair_bound [DecidableEq β] [DecidableEq γ] (a : ∀ x ∈ I.image f, ((cl I f x).image g).card ≤ K) :
    (I.image fun i => (f i,g i)).card ≤ (I.image f).card*K := by
  rw [← sum_classes]
  exact (sum_le_sum a).trans_eq (by simp)

end
end Voronoi.Tickets
