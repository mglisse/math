import Voronoi.Spots.Tags

/-!
# Coloring the requests and taking the interval spanned by the contacts
-/

namespace Voronoi.Spots

open Finset Exponent Exponent.Count Exponent.Spatial Log Anchors Orders.Space
open scoped Classical
noncomputable section

variable {E ι : Type} [MetricSpace E] {S : Finset E} {f : Grid S}
variable {x y z : E} {v u t k s D a : ℕ} {K R ε : ℝ} {w : E → ℕ}
variable {b : ℕ → E → Bool} {V : ι → Finset E} {T U : Finset ι}


variable {B F n : ℕ}

abbrev Palette (B k D : ℕ) := Fin (B*2+1) × Fin k × Fin (2^(D*2))

/-- Each shade fixes a grid, a residue of the coarse level and a subset index. -/
theorem colors (S : Finset E) (p : Packing E 8 B)
    (mk : 0 < k) (q : Packing E (2*16^k+2) D)
    (full : ∀ i ∈ T, (V i).Nonempty) (sub : ∀ i ∈ T, V i ⊆ S)
    (pos : ∀ i ∈ T, 0 < width (V i)) :
    ∃ (g : ℕ → Grid S) (c : ι → Palette B k D),
      ∀ i ∈ T, Chosen (g (c i).1) k (c i).2.1 (c i).2.2 (V i) := by
  obtain ⟨g,u⟩ := grids p S
  have ex (i) (m : i ∈ T) : ∃ a : Palette B k D,
      Chosen (g a.1) k a.2.1 a.2.2 (V i) := by
    obtain ⟨v,l,f⟩ := u _ (sub i m) _ (pos i m) rfl
    obtain ⟨s,a,t,b,h⟩ := at_level mk q f (sub i m) (pos i m) (full i m)
    exact ⟨(⟨v,l⟩,⟨s,a⟩,⟨t,b⟩),h⟩
  letI : Nonempty (Palette B k D) := ⟨(⟨0,by omega⟩,⟨0,mk⟩,⟨0,by positivity⟩)⟩
  choose! c a using ex
  exact ⟨g,c,a⟩

/-- At every time between the first and last contacts, the underlying point is good. -/
structure Layout (S : Finset E) (T : Finset ι) (V : ι → Finset E) (ε : ℝ) (F : ℕ) where
  rank : E → ℕ
  left : ι → ℕ
  right : ι → ℕ
  ordered : ∀ i ∈ T, left i ≤ right i
  endpt : ∀ i ∈ T, ∃ x ∈ V i, right i = rank x
  inner : ∀ i ∈ T, ∀ x ∈ V i, left i ≤ rank x ∧ rank x ≤ right i
  good : ∀ i ∈ T, ∀ y ∈ S, left i ≤ rank y → rank y ≤ right i →
    ∃ x ∈ V i, dist y x ≤ ε * width (V i)
  select : ∀ {n a : ℕ} (A : Fin n → Finset E), Intervals S rank univ A →
    need F a ≤ n → Selected univ A a 200 (width S + 1)

theorem layout [Nonempty E] (small : s < k)
    (pack : Packing E (200*(4*16^k)+2) F) (large : 512 ≤ 16^k * ε)
    (full : ∀ i ∈ T, (V i).Nonempty) (sub : ∀ i ∈ T, V i ⊆ S)
    (chosen : ∀ i ∈ T, Chosen f k s n (V i)) :
    Nonempty (Layout S T V ε F) := by
  obtain ⟨w,h⟩ := (parts f small (marked f k s n)).ranks
  choose! x mx l using fun i m => exists_min_image (V i) w (full i m)
  choose! y my r using fun i m => exists_max_image (V i) w (full i m)
  refine ⟨w,w ∘ x,w ∘ y,fun i m => l _ m _ (my _ m),
    fun i m => ⟨_,my i m,rfl⟩,fun i m _ p => ⟨l _ m _ p,r _ m _ p⟩,?_,?_⟩
  · intro i a z p u v
    obtain ⟨t,q,j,g⟩ := selected small (sub i a) large (chosen i a)
    have e := (j _ (mx i a)).trans (j _ (my i a)).symm
    have d := h.between t (Nat.zero_le _) _ (sub i a (mx i a)) _ p _ (sub i a (my i a)) u v e
    exact g _ p (d.symm.trans (j _ (mx i a)))
  · intro a d A ord many
    refine select h ord (by norm_num) pack (by simpa using many)
      (add_pos_of_nonneg_of_pos (Spatial.nonneg _) one_pos) ?_
    exact (monotone (biUnion_subset.mpr ord.inside)).trans (le_add_of_nonneg_right zero_le_one)

end
end Voronoi.Spots
