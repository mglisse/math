import Voronoi.Exponent.PartitionStage

/-!
# Retaining prescribed roles by one coloring of the labels

This is a finite double count. The prescription may depend on the
particular mark and on the entire input.
-/

namespace Voronoi.Exponent.Count.Color

open Finset
open scoped Classical

variable {α β : Type*} [Fintype α] [Fintype β]

def Agrees (role : Finset α → α → β) (S : Finset α) (f : α → β) := ∀ x ∈ S, f x = role S x

noncomputable def kept (M : Finset (Finset α)) (role : Finset α → α → β) (f : α → β) :=
  M.filter fun S => Agrees role S f

theorem pointwise (role : Finset α → α → β) (S : Finset α) :
    (univ : Finset (α → β)).card ≤
    (univ.filter (Agrees role S)).card * (Fintype.card β)^S.card := by
  let g (f : α → β) (x : α) := if x ∈ S then role S x else f x
  let pair (f : α → β) := (g f, fun x : S => f x)
  let T := (univ.filter (Agrees role S)) ×ˢ (univ : Finset (S → β))
  have maps : Set.MapsTo pair (univ : Finset (α → β)) T := by
    intro f _
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun x hx => if_pos hx⟩,mem_univ _⟩
  have inj : Function.Injective pair := by
    intro f h eq
    funext x
    by_cases inS : x ∈ S
    · exact congrFun (congrArg Prod.snd eq) ⟨x,inS⟩
    · simpa only [pair,g,if_neg inS] using congrFun (congrArg Prod.fst eq) x
  have size := card_le_card_of_injOn _ maps inj.injOn
  simpa only [T,card_product,card_univ,Fintype.card_fun,Fintype.card_coe] using size

theorem transpose (M : Finset (Finset α)) (role : Finset α → α → β) :
    ∑ S ∈ M, (univ.filter (Agrees role S)).card =
    ∑ f : α → β, (kept M role f).card := by
  have eq := sum_comm (s:=M) (t:=(univ : Finset (α → β)))
    (f:=fun S f => if Agrees role S f then 1 else (0:ℕ))
  simpa only [sum_boole,Nat.cast_id,kept] using eq

theorem retain [Nonempty β] {k : ℕ} (M : Finset (Finset α))
    (size : ∀ S ∈ M, S.card = k) (role : Finset α → α → β) :
    ∃ f : α → β, M.card ≤ (Fintype.card β)^k * (kept M role f).card := by
  let C := (univ : Finset (α → β))
  let D := (Fintype.card β)^k
  obtain ⟨f,hf,top⟩ := exists_max_image C (fun g => (kept M role g).card) univ_nonempty
  have all : M.card*C.card ≤ (∑ S ∈ M, (univ.filter (Agrees role S)).card)*D := by
    rw [sum_mul]
    refine le_trans (sum_const_nat (s:=M) (f:=fun _ => C.card) (fun _ _ => rfl)).ge ?_
    exact sum_le_sum fun S hs => by simpa only [size _ hs,D] using pointwise role S
  rw [transpose] at all
  have bound : ∑ g ∈ C, (kept M role g).card ≤ C.card*(kept M role f).card :=
    (sum_le_sum top).trans_eq (sum_const_nat (fun _ _ => rfl))
  refine ⟨f,Nat.le_of_mul_le_mul_right ?_ (card_pos.mpr ⟨_,hf⟩)⟩
  exact (all.trans (Nat.mul_le_mul_right D bound)).trans_eq (by unfold D; ring)

end Voronoi.Exponent.Count.Color
