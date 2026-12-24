import Voronoi.Lengths.Rule

/-!
# One very short chord and two long ones
-/

namespace Voronoi.Lengths

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs
variable {b : Finset S.label → ℕ}
open Powers
variable {f : Frame R3} {o o' o₁ o₂ : Bool} {π : ℕ → ℕ}

abbrev threshold : ℝ := 10^11

theorem smaller (mi : i ∈ S.M) (fail : ¬Soft.Large S threshold i) : ¬Soft.Large S 4 i := by
  intro h
  apply fail
  intro x mx y my ne
  have v := S.positive_d _ mi
  have w : 0 ≤ Soft.span S i x y := le_max_of_le_left (norm_nonneg _)
  have l : 0 < length S i x y := length_pos ⟨mi,mx,my,ne⟩
  have g : 0 ≤ Soft.gap S x y := Bundle.gap_nonneg _ _
  unfold threshold
  rcases h _ mx _ my ne with b|⟨b,d⟩|b
  · left; linarith only [b,l]
  · right; left
    exact ⟨by linarith only [b,mul_nonneg w v.le],by linarith only [d,w]⟩
  right; right
  linarith only [b,mul_nonneg g v.le]

structure Roles (S : Sample R3 χ) (i : Finset S.label) (x y z : S.label) : Prop where
  hit : S.Hit i x y
  first : S.Hit i x z
  last : S.Hit i y z
  eq : i = {x,y,z}
  gap : threshold*length S i x y < S.d i

theorem roles (mi : i ∈ S.M) (sz : i.card = 3) (fail : ¬Soft.Large S threshold i) :
    ∃ x y z, Roles S i x y z := by
  unfold Soft.Large at fail
  push Not at fail
  obtain ⟨x,mx,y,my,ne,l,_⟩ := fail
  have e : ((i.erase x).erase y).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,my⟩),card_erase_of_mem mx,sz]
  obtain ⟨z,hz⟩ := card_pos.mp (e.trans_gt one_pos)
  obtain ⟨ey,mz⟩ := mem_erase.mp hz
  obtain ⟨ex,m⟩ := mem_erase.mp mz
  refine ⟨x,y,z,⟨mi,mx,my,ne⟩,⟨mi,mx,m,ex.symm⟩,⟨mi,my,m,ey.symm⟩,?_,l⟩
  symm
  exact eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨mx,insert_subset_iff.mpr
    ⟨my,singleton_subset_iff.mpr m⟩⟩) (by simp [sz,ne,ex.symm,ey.symm])

namespace Roles
variable (h : Roles S i x y z)
include h

theorem flip : Roles S i y x z := by
  refine ⟨h.hit.symm,h.last,h.first,h.eq.trans (insert_comm ..),?_⟩
  rw [length_comm]
  exact h.gap

theorem short : ShortAt S i x y := by
  have g := h.gap
  unfold threshold at g
  unfold ShortAt
  linarith only [g,length_pos h.hit]

theorem long (sz : i.card = 3) : S.d i ≤ 2*length S i x z := by
  by_contra! no
  exact h.last.ne (Powers.same sz h.hit h.first h.short no).symm

theorem wide (sz : i.card = 3) : 10^10*length S i x y ≤ length S i x z := by
  have g := h.gap
  unfold threshold at g
  linarith only [g,h.long sz,length_pos h.hit]

end Roles

end
end Voronoi.Lengths
