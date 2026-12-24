import Voronoi.Spans.Recover

/-!
# The cost of reconstructing a family from starts and points
-/

namespace Voronoi.Spans

open Finset Exponent Exponent.Count Rounding
open scoped Classical
noncomputable section

variable {α ι β : Type} [Fintype α] [LinearOrder α] [Fintype ι] [LinearOrder ι]
variable {a : ι → ι} {g : ι → Finset α} {i j t u : ι}
variable {S T : Finset α} {x y : α} {e : α × α} {U V : Finset ι}
variable {B : α × α → Finset ι} {C D K L n m b h k : ℕ}

variable (f : Flow B C D)
variable {H : α × α → Finset ι} {R : Finset (ι × Finset α)}

def decode (n : ℕ) (d : ι × Finset α) :=
  if 2 ≤ d.2.card ∧ d.2.card ≤ n then
    Storage.generate (f.out d.1) d.2 (n-d.2.card)
  else ∅

omit [Fintype ι] in
theorem decode_size (cap : n ≤ 4) (d : ι × Finset α) :
    (decode f n d).card ≤ (4*(4*D+1))^2 := by
  unfold decode
  split
  next h =>
    refine (Storage.generate_card (K:=4) (B:=4*D+1) _ _
      (fun x => (f.out_size _ x).trans (Nat.le_succ _)) _ (by omega)).trans ?_
    exact Nat.pow_le_pow_right (by omega) (by omega)
  next => simp

theorem decoded (v : Visits g a B) (p : Supplies g a (points f) R)
    (size : ∀ i, (g i).card = n) (low : 2 ≤ n) (cap : n ≤ 4) :
    (univ.image g).card ≤ (R.card + 4*C) * (4*(4*D+1))^2 := by
  have sub : univ.image g ⊆ (book f R).biUnion (decode f n) := by
    intro S m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    obtain ⟨t,T,mt,pt,ct,z,_⟩ := recover f v p (i:=i) Subset.rfl (low.trans_eq (size i).symm)
    rw [size i] at ct z
    exact mem_biUnion.mpr ⟨(t,T),mt,by
      simp only [decode,pt,ct,and_self,if_true]
      exact z⟩
  exact (card_le_card sub).trans
    ((Storage.union_card_le _ _ (fun d _ => decode_size f cap d)).trans
      (Nat.mul_le_mul_right _ (book_size f R)))

/-- Each pair has a list of points. It suffices to find a short list
of records hitting intervals where a whole subset has such points. -/
def Inner (g : ι → Finset α) (a : ι → ι) (K : ℕ) :=
  ∀ H, ∃ R, Supplies g a H R ∧ R.card ≤ (∑ e, (H e).card)*K

def expense (D K : ℕ) := (16*K+4) * (4*(4*D+1))^2

include f in
theorem combine (v : Visits g a B) (p : Inner g a K)
    (size : ∀ i, (g i).card = n) (low : 2 ≤ n) (cap : n ≤ 4) :
    (univ.image g).card ≤ C * expense D K := by
  obtain ⟨R,s,w⟩ := p (points f)
  refine (decoded f v s size low cap).trans ?_
  have b := w.trans (Nat.mul_le_mul_right K (points_size f))
  exact (Nat.mul_le_mul_right _ (Nat.add_le_add_right b (4*C))).trans_eq
    (by unfold expense; ring)

end
end Voronoi.Spans
