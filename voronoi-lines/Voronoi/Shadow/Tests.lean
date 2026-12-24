import Voronoi.Shadow.Bound
import Voronoi.Germ.Selection

/-!
# Deleting one color while retaining all the tests on the other colors
-/

namespace Voronoi.Shadow

open Finset Exponent Exponent.Count Nearest Arbitrary
open scoped Classical
noncomputable section

variable {α : Type} [LinearOrder α] {M U : Finset (Finset α)}
variable {m n d k : ℕ} {S T V : Finset α} {e : α × α}
open Germ
variable [Fintype α] {L : α → Site R3} {X : Finset α → R3} {c : α → Fin 4}

/-- Three marked winners. Other lines may still tie. The bound on
exceptional centers is the same as for the original four winners. -/
structure Triangle (L : α → Site R3) [Fintype α] (M : Finset (Finset α))
    (X : Finset α → R3) (c : α → Fin 4) : Prop where
  size : ∀ W ∈ M, W.card = 3
  colors : ∀ W ∈ M, Set.InjOn c (W : Set α)
  weak : ∀ W ∈ M, Weak L W (X W)
  sep : ∀ W ∈ M, Separate L W (X W)
  once : ∀ U ∈ M, ∀ W ∈ M, X U = X W → ∀ i ∈ U, ∀ j ∈ U, i ≠ j → i ∈ W → j ∈ W → U = W
  tests : ∀ S : Finset α, ∃ E : Finset R3, E.card ≤ Germ.cost Germ.limit S.card ∧
    ∀ W ∈ M, X W ∉ E → ∀ i ∈ W, ∀ j ∈ W, i ≠ j → i ∈ S → j ∈ S →
      (∀ l ∈ S, c l = c i ∨ c l = c j) → Exposed L (S ∩ winners L (X W)) (X W) i j

def TripleCost (n d : ℕ) :=
  ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α → Fintype.card α ≤ n →
    ∀ L : α → Site R3, Distinct L → ∀ M X c, Triangle L M X c → M.card ≤ d*(support M).card

omit [LinearOrder α] in
theorem tested_sub (h : Tested L M X c) (u : U ⊆ M) : Tested L U X c := by
  refine ⟨fun _ a => h.size _ (u a),fun _ a => h.colors _ (u a),
    fun _ a => h.weak _ (u a),fun _ a => h.sep _ (u a),fun _ a _ b => h.once _ (u a) _ (u b),?_⟩
  intro S
  obtain ⟨E,p,q⟩ := h.tests S
  exact ⟨E,p,fun _ m => q _ (u m)⟩

def faces (M : Finset (Finset α)) (c : α → Fin 4) (b : Fin 4) :=
  (triples M).filter fun T => b ∉ T.image c

omit [Fintype α] in
theorem cover (M : Finset (Finset α)) (c : α → Fin 4) :
    triples M ⊆ univ.biUnion (faces M c) := by
  intro T mt
  obtain ⟨_,_,_,p⟩ := mem_triples.mp mt
  have b : ¬(univ : Finset (Fin 4)) ⊆ T.image c := by
    intro g
    have d₀ := (card_le_card g).trans card_image_le
    simp [p] at d₀
  obtain ⟨a,ma,v⟩ := not_subset.mp b
  exact mem_biUnion.mpr ⟨a,ma,mem_filter.mpr ⟨mt,v⟩⟩

theorem remove_color (h : Tested L M X c) (m₀ : S ∈ M) {b : Fin 4}
    (m₁ : T ∈ faces M c b) (u : T ⊆ S) :
    T = S.filter fun i => c i ≠ b := by
  obtain ⟨mt,v⟩ := mem_filter.mp m₁
  obtain ⟨_,_,_,p⟩ := mem_triples.mp mt
  have count : (S.image c).card = 4 := (card_image_of_injOn (h.colors _ m₀)).trans (h.size _ m₀)
  have f : S.image c = univ := eq_univ_of_card _ (by simpa using count)
  obtain ⟨j,mj,eq⟩ := mem_image.mp (show b ∈ S.image c by rw [f]; exact mem_univ _)
  apply eq_of_subset_of_card_le
  · intro i mi
    exact mem_filter.mpr ⟨u mi,fun e => v (mem_image.mpr ⟨i,mi,e⟩)⟩
  have z : S.filter (fun i => c i ≠ b) ⊆ S.erase j := by
    intro i mi
    obtain ⟨a,q⟩ := mem_filter.mp mi
    exact mem_erase.mpr ⟨fun e => q (e ▸ eq),a⟩
  exact (card_le_card z).trans (by rw [card_erase_of_mem mj,h.size _ m₀,p])

theorem project (h : Tested L M X c) (b : Fin 4) :
    ∃ Y, Triangle L (faces M c b) Y c := by
  have pick (T : Finset α) : ∃ S, T ∈ faces M c b → S ∈ M ∧ T ⊆ S ∧ T.card = 3 := by
    by_cases t : T ∈ faces M c b
    · obtain ⟨S,hS,v⟩ := mem_triples.mp (mem_filter.mp t).1
      exact ⟨S,fun _ => ⟨hS,v⟩⟩
    exact ⟨∅,fun z => (t z).elim⟩
  choose f hf using pick
  refine ⟨X ∘ f,fun _ m => (hf _ m).2.2,?_,?_,?_,?_,?_⟩
  · exact fun _ a => (h.colors _ (hf _ a).1).mono (hf _ a).2.1
  · exact fun _ a i p => h.weak _ (hf _ a).1 i ((hf _ a).2.1 p)
  · exact fun _ a => (h.sep _ (hf _ a).1).mono (hf _ a).2.1
  · intro U u T v eq i x j y ne a₁ a₂
    obtain ⟨s,t,_⟩ := hf _ u
    obtain ⟨l,r,_⟩ := hf _ v
    have p := h.once _ s _ l eq i (t x) j (t y) ne (r a₁) (r a₂)
    rw [remove_color h s u t,remove_color h l v r,p]
  intro V
  obtain ⟨E,p,q⟩ := h.tests V
  refine ⟨E,p,?_⟩
  intro T m₀ out i mi j mj
  obtain ⟨s,t,_⟩ := hf _ m₀
  intro ne a z colors
  convert q _ s out _ (t mi) _ (t mj) ne a z colors using 1
  congr 2
  exact Subsingleton.elim _ _

end
end Voronoi.Shadow
