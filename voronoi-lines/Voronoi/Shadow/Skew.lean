import Voronoi.Shadow.Half

/-!
# Quartets from the exact estimate on skew lines alone
-/

namespace Voronoi.Shadow

open Finset Exponent Exponent.Count Nearest Arbitrary
open scoped Classical
noncomputable section

variable {α : Type} [LinearOrder α] {M U : Finset (Finset α)}
variable {m n d k : ℕ} {S T V : Finset α} {e : α × α}
open Germ
variable [Fintype α] {L : α → Site R3} {X : Finset α → R3} {c : α → Fin 4}

/-- Only triples in the indicated input are required to be exact.
We quantify over smaller inputs so as to use the same coefficient. -/
def SkewCost (n d : ℕ) :=
  ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α → Fintype.card α ≤ n →
    ∀ L : α → Site R3, Skew L → ∀ M, Family L M 1 → M.card ≤ d*(support M).card

omit [LinearOrder α] [Fintype α] in
theorem restrict_sites (s : Skew L) (V : Finset α) : Skew (sample L V) :=
  ⟨fun _ _ h => s.disjoint _ _ (fun e => h (Subtype.ext e)),
    fun _ _ h => s.angle _ _ (fun e => h (Subtype.ext e))⟩

omit [Fintype α] in
theorem restriction (f : Family L M 2) (u : U ⊆ triples M)
    (keep : ∀ T ∈ U, ∃ S ∈ M, V ∩ S = T) :
    Family (sample L V) (U.image (inside V)) 1 := by
  intro T h
  obtain ⟨A,a,rfl⟩ := mem_image.mp h
  obtain ⟨S,m,q⟩ := keep A a
  obtain ⟨_,_,_,three⟩ := mem_triples.mp (u a)
  obtain ⟨_,x,w⟩ := f _ m
  have t : A ⊆ V := q ▸ inter_subset_left
  have r : A ⊆ S := q ▸ inter_subset_right
  refine ⟨(inside_card t).trans three,x,sample_exact
    (T:=S) (card_pos.mp (by omega)) ?_ ?_ ?_⟩
  · rw [← q]; ext; simp
  · exact fun _ l _ p => w.tie (r l) (r p)
  exact fun _ l _ p => w.strict l p

theorem SkewCost.shadow (g : SkewCost n d)
    (bound : Fintype.card α ≤ n) (s : Skew L) (f : Family L M 2) :
    (triples M).card ≤ 16*d*(support M).card := by
  obtain ⟨V,U,u,p,r⟩ := capture (M:=M) (fun S m => (f _ m).1)
  rcases U.eq_empty_or_nonempty with h|h
  · rw [h,card_empty] at p
    omega
  have sub (T) (t : T ∈ U) : T ⊆ V := by
    obtain ⟨S,_,q⟩ := r T t
    exact q ▸ inter_subset_left
  obtain ⟨T,t⟩ := h
  obtain ⟨_,_,_,three⟩ := mem_triples.mp (u t)
  have z : 1 ≤ Fintype.card V := by
    rw [Fintype.card_coe]
    have := card_le_card (sub _ t)
    omega
  have b : Fintype.card V ≤ n := by
    rw [Fintype.card_coe]
    exact (card_le_univ V).trans bound
  have e : (U.image (inside V)).card = U.card :=
    card_image_of_injOn fun _ a _ h => inside_inj (sub _ a) (sub _ h)
  have w := g z b _ (restrict_sites s V) _ (restriction f u r)
  rw [e] at w
  rw [mul_assoc]
  exact p.trans (Nat.mul_le_mul_left _ (w.trans (Nat.mul_le_mul_left _
    ((inside_pairs V U).trans (card_le_card ((support_mono u).trans supported))))))

theorem SkewCost.four (g : SkewCost n d)
    (bound : Fintype.card α ≤ n) (s : Skew L) (f : Family L M 2) :
    M.card ≤ (144*d)^2 * (support M).card := by
  rw [show 144*d = 9*(16*d) by ring]
  exact quartets (fun _ m => (f _ m).1) (fun _ u =>
    g.shadow bound s (fun _ h => f _ (u h)))

end
end Voronoi.Shadow
