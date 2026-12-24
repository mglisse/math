import Voronoi.Radix.Region
import Voronoi.Radix.Share

/-!
# Counting all the copies of the keys
-/

namespace Voronoi.Radix

open Finset Repetition
open scoped Classical
noncomputable section

variable {h j i a b x y k m n u v : ℕ}
open Revisits Fine Depot Timeline Tickets Branches Lanes Heavy Origins
variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι}
variable {p r s t : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {g : ι → ν} {a : Trio ι α}
variable [PartialOrder γ]

/-- Group first by light edges. The local estimate may use the
full short name and keep the coarse nodes on the long pairs. -/
theorem count (tree : Forest γ) (sz : I.card ≤ 2^h)
    (up : ∀ i ∈ I, r i ≤ p i) (lo : ∀ i ∈ I, p i ≤ s i)
    (last : ∀ J ⊆ I, ∀ o, Region I J p r o →
      J.card ≤ price J a (fun i => (r i,s i,k i)) p * m) :
    I.card ≤ price I a (fun i => (r i,s i,k i)) p * (fee h * m) := by
  rcases I.eq_empty_or_nonempty with z|ne
  · rw [z,card_empty]; exact Nat.zero_le _
  obtain ⟨C,size,c,f⟩ := restrict_sites r p s sz ne
  have ord : Forest C := below tree
  have a₀ (i) (y : i ∈ I) : c (r i) ≤ c (p i) := by
    change (c (r i)).val ≤ (c (p i)).val
    rw [(f i y).1,(f i y).2.1]
    exact up i y
  have b₀ (i) (y : i ∈ I) : c (p i) ≤ c (s i) := by
    change (c (p i)).val ≤ (c (s i)).val
    rw [(f i y).2.1,(f i y).2.2]
    exact lo i y
  obtain ⟨L,g,b,t⟩ := assign ord size I (c ∘ p) (c ∘ r) (c ∘ s) a₀ b₀
  have short : Parts I a.short (fun i => (r i,s i,k i)) g (fee h) := by
    intro J j same
    rcases J.eq_empty_or_nonempty with z|⟨i,u⟩
    · simp [z]
    have sub : J.image g ⊆ offers ord h (c (r i)) (c (s i)) := by
      intro z m
      obtain ⟨v,l,rfl⟩ := mem_image.mp m
      obtain ⟨er,q⟩ := Prod.mk.inj (same i u v l).2
      obtain ⟨es,_⟩ := Prod.mk.inj q
      rw [er,es]
      exact (t _ (j l)).2.2
    exact (card_le_card sub).trans ((offers_card ..).trans (by unfold fee; omega))
  have long (v) : Parts I (a.long v) p g (fee h) := by
    intro J j same
    rcases J.eq_empty_or_nonempty with z|⟨i,u⟩
    · simp [z]
    have sub : J.image g ⊆ L (c (p i)) := by
      intro z m
      obtain ⟨w,l,rfl⟩ := mem_image.mp m
      rw [(same i u w l).2]
      exact (t _ (j l)).1
    exact (card_le_card sub).trans ((b _).trans (by unfold fee; omega))
  apply distribute short long
  intro z _
  have small := cl_sub I g z
  have reg := chosen (g:=g) (p:=c ∘ p) (r:=c ∘ r) (fun i m => (t i m).2.1) z
  exact last _ small _ (reg.map small Subtype.val (fun _ _ l => l)
    (fun _ u => (f _ u).2.1) (fun _ u => (f _ u).1))

end
end Voronoi.Radix
