import Voronoi.OneBand.Costs
import Voronoi.Branches.Bills
import Voronoi.Branches.Recover

/-!
# Counting sets of labels on vertical paths by two traversals
-/

namespace Voronoi.Branches

open Finset Exponent Exponent.Count Rounding
open scoped Classical
noncomputable section

variable {α ι β γ δ : Type} [Fintype α] [LinearOrder α] [Fintype ι]
variable [Fintype γ] [PartialOrder γ] [LinearOrder δ]
variable {p q : ι → γ} {g : ι → Finset α} {i j t u : ι}
variable {S T : Finset α} {x y : α} {e : α × α} {U V : Finset ι}
variable {a b c d r s : γ} {w v : γ → δ} {A B : Finset γ}
variable {C D F G K L M n m h k : ℕ}

def toll (m h D F K : ℕ) :=
  locations m h F * (K+1) * (4*(2*runs m h D+1))^2

/-- It suffices to find a small set of records for the marks where
every remaining pair has a point on the path. -/
theorem count (τ : Tree γ F) (o : Walks w v) (low : ∀ i, p i ≤ q i)
    (size : ∀ i, (g i).card = n) (pn : 2 ≤ n) (cap : n ≤ 4) (sm : Fintype.card ι ≤ 2^h)
    (l : Steps g p q w m D) (r : Steps g p q v m D) (b : Inner g p q K) :
    (univ.image g).card ≤ (support (univ.image g)).card * toll m h D F K := by
  rcases (univ.image g).eq_empty_or_nonempty with e|⟨S,m⟩
  · rw [e,card_empty]; exact Nat.zero_le _
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  have pos : 0 < (support (univ.image g)).card := by
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp
      (show 1 < (g i).card from pn.trans_eq (size i).symm)
    have t := mem_image_of_mem g (mem_univ i)
    apply card_pos.mpr
    rcases ne.lt_or_gt with q|q
    · exact ⟨(x,y),mem_biUnion.mpr ⟨_,t,mem_two.mpr ⟨hx,hy,q⟩⟩⟩
    exact ⟨(y,x),mem_biUnion.mpr ⟨_,t,mem_two.mpr ⟨hy,hx,q⟩⟩⟩
  obtain ⟨H,out,j,s,f⟩ := service τ o low (fun i => (size i).trans_le cap) pos sm l r
  obtain ⟨R,x,z⟩ := b H
  refine (decoded τ low j f x size pn cap).trans ?_
  exact (Nat.mul_le_mul_right _ (Nat.add_le_add (z.trans (Nat.mul_le_mul_right _ s)) s)).trans_eq
    (by unfold toll; ring)

/-- Each pair pays for the colors visible at a single node. The
color of a subset can be chosen independently at each mark. -/
theorem by_color {z : ι → Finset α → β} (τ : Tree γ F) (o : Walks w v) (low : ∀ i, p i ≤ q i)
    (size : ∀ i, (g i).card = n) (pn : 2 ≤ n) (cap : n ≤ 4) (sm : Fintype.card ι ≤ 2^h)
    (l : Steps g p q w m D) (r : Steps g p q v m D)
    (b : Spans.Inside g z K) (pay : Overlap g p q z L) :
    (univ.image g).card ≤ (support (univ.image g)).card * toll m h D F (L*K) :=
  count τ o low size pn cap sm l r (inner τ b pay low)

open Repetition.Small

theorem toll_at {j₀ : ℕ} (m F : ℕ) {f y : ℕ → ℕ} (d : Agreement.Bound j₀ f) (p : Agreement.Bound j₀ y) :
    Agreement.Bound j₀ (fun h => toll m h (f h) F (y h)) := by
  have r := Recursive.price j₀ (2*m)
  have c := (Agreement.Bound.const 16).mul ((Agreement.Bound.const 4).mul (r.add (Agreement.Bound.const 1)))
  have s := (Agreement.Bound.const 4).mul (((Agreement.Bound.const 4).mul (r.mul d)).add (Agreement.Bound.const 4))
  exact (((c.add c).mul (Agreement.Bound.const (2*(F+1)))).mul (p.add (Agreement.Bound.const 1))).mul
    (((Agreement.Bound.const 4).mul (((Agreement.Bound.const 2).mul s).add (Agreement.Bound.const 1))).pow 2)

theorem toll_small (m F : ℕ) {f y : ℕ → ℕ} (d : Repetition.Small f) (p : Repetition.Small y) :
    Repetition.Small (fun h => toll m h (f h) F (y h)) := by
  exact (toll_at m F d.iterated p.iterated).small

theorem linear : toll m h D F (L*K) ≤ (L+1)*toll m h D F K := by
  have e : L*K+1 ≤ (L+1)*(K+1) := by nlinarith
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e)).trans_eq (by unfold toll; ring)

end
end Voronoi.Branches
