import Voronoi.Easy.Payment

/-!
# Deleting unused colors preserves the two geometric tests
-/

namespace Voronoi.Easy

open Finset Exponent Exponent.Count Nearest Arbitrary Shadow Germ Bisectors Links
open scoped Classical
noncomputable section

variable {α : Type} {L : α → Site R3} {S T W : Finset α} {i j k l : α}
variable {Y : R3} {d h : ℝ} {a b x y : Site R3}
variable [LinearOrder α] [Fintype α] {M F G : Finset (Finset α)}
variable {X : Finset α → R3} {c : α → Fin 4} {e : α × α}
variable {n m r s p D : ℕ} {f : ℕ → ℕ}

omit [LinearOrder α] [Fintype α] in
theorem Simple.restrict {q : α → Prop} [DecidablePred q] (p : Simple L T Y)
    (keep : ∀ i ∈ T, q i) : Simple (fun i : Subtype q => L i.val) (T.subtype q) Y := by
  obtain ⟨d,h,g⟩ := p
  refine ⟨d,fun _ a _ b => h _ (mem_subtype.mp a) _ (mem_subtype.mp b),?_⟩
  rcases g with r|⟨a,u,b,v,m⟩
  · exact .inl fun _ a _ b ne =>
      r _ (mem_subtype.mp a) _ (mem_subtype.mp b) (fun x => ne (Subtype.ext x))
  · exact .inr ⟨⟨a,keep a u⟩,mem_subtype.mpr u,⟨b,keep b v⟩,mem_subtype.mpr v,m⟩

theorem move (t : Triangle L G X c) (u : ∀ T ∈ G, Simple L T (X T))
    {q : α → Prop} [DecidablePred q] (keep : ∀ T ∈ G, ∀ i ∈ T, q i)
    {Y : Finset (Subtype q) → R3} (v : ∀ T ∈ G, Y (T.subtype q) = X T) :
    ∀ T ∈ G.image (Finset.subtype q), T.card = 3 ∧
      Simple (fun i : Subtype q => L i.val) T (Y T) := by
  intro T m
  obtain ⟨J,g,rfl⟩ := mem_image.mp m
  rw [v J g]
  refine ⟨?_,(u J g).restrict (keep J g)⟩
  have b := congrArg Finset.card (subtype_map_of_mem (keep J g))
  rw [card_map,t.size _ g] at b
  exact b

end
end Voronoi.Easy
