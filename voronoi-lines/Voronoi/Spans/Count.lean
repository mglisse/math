import Voronoi.Spans.Outer

/-!
# The interval composition theorem
-/

namespace Voronoi.Spans

open Finset Exponent Exponent.Count Rounding
open scoped Classical
noncomputable section

variable {α ι β : Type} [Fintype α] [LinearOrder α] [Fintype ι] [LinearOrder ι]
variable {a : ι → ι} {g : ι → Finset α} {i j t u : ι}
variable {S T : Finset α} {x y : α} {e : α × α} {U V : Finset ι}
variable {B : α × α → Finset ι} {C D K L n m b h k : ℕ}

variable {z : ι → Finset α → β} {c : β} {H : α × α → Finset ι}

def toll (b h D K : ℕ) :=
  (4 * (Short.price (2*b) h + 1)) * expense (Rounding.scale (Short.price (2*b) h * D)) K

/-- Count a family of fixed size at most four using an outer test
on disjoint intervals and an inner count on point records. -/
theorem count (low : ∀ i, a i ≤ i) (size : ∀ i, (g i).card = n)
    (pn : 2 ≤ n) (cap : n ≤ 4) (sm : Fintype.card ι ≤ 2^h)
    (o : Outer g a b D) (p : Inner g a K) :
    (univ.image g).card ≤ (support (univ.image g)).card * toll b h D K := by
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
  obtain ⟨B,v⟩ := visits g low
  obtain ⟨f⟩ := flow (v.budget o sm) (v.small fun j => (size j).trans_le cap) (by positivity)
  exact (combine f v p size pn cap).trans_eq (by unfold toll; ring)

theorem by_color (low : ∀ i, a i ≤ i) (size : ∀ i, (g i).card = n)
    (pn : 2 ≤ n) (cap : n ≤ 4) (sm : Fintype.card ι ≤ 2^h)
    (o : Outer g a b D) (p : Inside g z K) (l : Overlap g a z L) :
    (univ.image g).card ≤ (support (univ.image g)).card * toll b h D (L*K) :=
  count low size pn cap sm o (inner p l low)

open Repetition.Small

theorem toll_small (b : ℕ) {f y : ℕ → ℕ} (d : Repetition.Small f) (p : Repetition.Small y) :
    Repetition.Small (fun h => toll b h (f h) (y h)) := by
  have r := price (2*b)
  have s := ((const 4).mul (r.mul d)).add (const 4)
  exact ((const 4).mul (r.add (const 1))).mul
    ((((const 16).mul p).add (const 4)).mul
      (((const 4).mul (((const 4).mul s).add (const 1))).pow 2))

end
end Voronoi.Spans
