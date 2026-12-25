import Voronoi.LocalJumps.Stars

/-!
# Paying once per list of local cuts
-/

namespace Voronoi.LocalJumps

open Finset Timeline Endpoint Rounding Log Exponent.Spatial Orders.Space Endpoint.Fork LocalGrid
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r L : ℕ} {K : ℝ} {x y : α} {i j l : ι}
variable {g : Grid p} {a : Bool} {e : α × α}
variable {d h b m R : ℕ} {u v w y' : Fork g A} {F G : Plot (Fork g A)}
variable {S' T : Finset (Fork g A)} {z z' : Tag α ι × Tag α ι} {c : Tag α ι}
variable {H : Finset (Tag α ι × Tag α ι)}
variable {f : Fork g A → Tag α ι × Tag α ι}
variable {U : Finset (α × α)} {q₀ j₀ : ℕ}

variable [Nonempty ι] [Fintype α] [Fintype ι]

open Recursive (cuts Settled bill watches watches_valid watches_cost ceiling packets)

open Recursive (reduced moments listed intervals)

theorem vertices {f : ℕ → ℕ} (a : Bool) (w : H → Bool → Fin b → ℕ)
    (p : ∀ z, w z a ∈ words g P f b (side a z.val)) :
    (univ.image (vertex w a)).card ≤ ∑ c, (reduced g P f c).card^b := by
  let S := univ.sigma (words g P f b)
  have sub : (univ.image (vertex w a)) ⊆ S.image (fun z => (z.1,z.2)) := by
    intro x h
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨⟨side a z.val,w z a⟩,mem_sigma.mpr ⟨mem_univ _,p z⟩,rfl⟩
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  unfold S
  rw [card_sigma]
  apply sum_le_sum
  intro i _
  rw [words,Repetition.words_size]
  exact Nat.pow_le_pow_left card_image_le b

theorem word_count {f : ℕ → ℕ} (test : Test g A L b C) (c : Copies H L)
    (q : ∀ z ∈ H, Allowed g A P f b z) :
    H.card ≤ C*(2*∑ c, (reduced g P f c).card^b) := by
  choose X w seen l using fun z : H => q z.val z.property
  have ord := ordered_at (g:=g) (w:=w) (X:=X)
    (fun z i => (seen z i).1) (fun z a => (l z a).2)
  have pay (a) := vertices a w (fun z => (l z a).1)
  rw [← Fintype.card_coe]
  refine (test _ _ (fun z : H => z.val) (vertex w) (fun i z => X z i) (enough c)
    (fun i z => (seen z i).2)
    (fun _ _ _ l => Subtype.ext (Prod.mk.inj l).1) ord).trans ?_
  apply Nat.mul_le_mul_left
  rw [two_mul]
  convert Nat.add_le_add (pay false) (pay true) using 1
  congr 3 <;> exact Subsingleton.elim _ _

end
end Voronoi.LocalJumps
