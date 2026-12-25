import Voronoi.OrderedLayers.Selection

/-!
# Comparison words around each vertex
-/

namespace Voronoi.OrderedLayers

open Finset Fast Homogeneous Cohesion
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}
variable {p t : ℕ} {L : Finset (Finset ι)} {v : α → β}

def Few (V : Bool → α → β) (E : Finset α) (W : Finset ι) (D : ι → α → ℕ)
    (c : α → ℕ) (p : ℕ) :=
  ∀ a S, Star (V a) E S → ∃ L : Finset (Finset ι), L.card ≤ p ∧ Covers c D W S L

theorem Few.keep (q : Few V E W D c p) (z : Refines V E U F) (s : I ⊆ W) :
    Few U F I D c p := by
  intro a S b
  obtain ⟨L,w,t⟩ := q a S
    ⟨b.sub.trans z.sub,b.size,fun _ _ l m => z.same (b.sub l) (b.sub m) (b.center l m)⟩
  refine ⟨L.image (fun J => I ∩ J),card_image_le.trans w,?_⟩
  intro x l y m v
  refine mem_image.mpr ⟨_,t l m v,?_⟩
  ext i
  by_cases u : i ∈ I
  · simp [word,u,s u]
  simp [word,u]

theorem pick (q : Few V E W D c p) (ml : 1 < m) (a : Bool) :
    FixedOrder.Pick (V a) E (m^p) m
      (fun T => ∃ J, Pattern (sameAs c D false) W J T) := by
  intro F u h
  obtain ⟨z,_,sz⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun x s => mem_image_of_mem (V a) s)
    (n:=m^p) (s:=F) (t:=F.image (V a)) (by rwa [mul_comm])
  let S := F.filter fun x => V a x = z
  have sm : 0 < m := by omega
  have r : 1 < S.card := (Nat.one_le_pow p m sm).trans_lt sz
  have g : Star (V a) F S :=
    ⟨filter_subset ..,r,fun _ _ w t => (mem_filter.mp w).2.trans (mem_filter.mp t).2.symm⟩
  obtain ⟨_,b,d⟩ := q _ _ (g.enlarge u)
  obtain ⟨T,v,y,s⟩ := monotone (a:=false) d sm b sz
  exact ⟨T,⟨v.trans g.sub,by omega,fun _ _ w t => g.center (v w) (v t)⟩,y,s⟩

end
end Voronoi.OrderedLayers
