import Voronoi.Tables.Data

/-!
# A long pair uses at most three separated indices per record
-/

namespace Voronoi.Tables

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Rails Precision SpatialTree Portions
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {a t : Finset S.label → ℝ}
variable {A B : Finset ↥S.M} {i j k l : ↥S.M} {n m K D : ℕ}
variable {b : ↥S.M → ℕ} {x y z : ↥S.M → S.label} {R : ↥S.M → ℝ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {s u v : ↥S.M → Node f}
variable {U : Finset ((S.label × S.label) × Node f)}

open Stretch

variable (h : Bands S a A n b) (p : Side S a t A n b x y z) (q : Placed S t A u)
include h p

theorem drop (hi : i ∈ A) (hj : j ∈ A) (lt : b i < b j) :
    power n (b i)^4*a j.val ≤ 1 :=
  (mul_le_mul_of_nonneg_right (h.gap _ hi _ hj lt) (p.both _ hj).pa.le).trans (h.low _ hj)

include q

theorem four {e} (m : Fin 4 → ↥S.M) (within : ∀ t, m t ∈ A)
    (order : StrictMono (b ∘ m)) (fixed : ∀ t, record x z u (m t) = e) : False := by
  let Z := e.2
  have data (t₀ : Fin 4) :
      Both S a t (m t₀).val e.1.1 (y (m t₀)) e.1.2 (power n (b (m t₀))) ∧
      Tilted.Located S t Z.center Z.radius (m t₀).val := by
    have d := fixed t₀
    rw [← d,show Z = u (m t₀) from congrArg Prod.snd d.symm]
    exact ⟨p.both _ (within t₀),q _ (within t₀)⟩
  have cap (r : Fin 4) : ShortPairs.angle S (m 0).val (m r).val e.1.1 ≤ 1 := by
    rw [← fixed 0]
    exact p.cap _ (within 0) _ (within r) (key.mp ((fixed r).trans (fixed 0).symm)).1
  have d {i j : Fin 4} (l : i < j) :=
    drop h p (within i) (within j) (order l)
  have w (i j : Fin 4) (l : i < j) := (data i).1.fall (data j).1
    (data i).2 (data j).2 (d l)
  obtain ⟨_,f,g⟩ := w 0 1 (by decide)
  obtain ⟨_,a,_⟩ := w 1 2 (by decide)
  obtain ⟨_,t,_⟩ := w 2 3 (by decide)
  have near := (data 0).1.close (data 0).2 (data 2).2 ⟨_,(data 2).1.hit,(data 2).1.short⟩
  exact Stretch.four f a t g near (cap 1) (cap 2)

omit h p q in
theorem placed_iff {ι κ γ : Type} {A : Finset ι} {b : ι → γ} {f : ι → κ} {e : κ} {w : γ} :
    w ∈ places A b f e ↔ ∃ i ∈ A, f i = e ∧ b i = w := by simp [Portions.places,and_assoc]

theorem few : Few A b (record x z u) 3 := by
  intro e
  by_contra! big
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq
    (show 4 ≤ _ from big)
  let d := T.orderEmbOfFin sz
  choose m l a r using fun i : Fin 4 => placed_iff.mp (sub (T.orderEmbOfFin_mem sz i))
  refine four (e:=e) h p q m l ?_ a
  intro i j lt
  rw [Function.comp_apply,Function.comp_apply,r i,r j]
  exact d.strictMono lt

end
end Voronoi.Tables
