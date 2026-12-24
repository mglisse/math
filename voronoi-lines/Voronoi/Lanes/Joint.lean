import Voronoi.Lanes.Scan

/-!
# Two traversals give one list of actual cells
-/

namespace Voronoi.Lanes

open Finset Timeline Tickets Branches
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {x y : ι → τ} {w w' : γ → τ}
variable {b n D K L h m F : ℕ}

variable [LinearOrder τ] {A B : Finset ((α × α) × γ)} {out out' : τ → α → Finset α}
variable [PartialOrder γ] [Fintype γ]

/-- Work on the fibers of the two lists. A branch point and its
children suffice each time two records separate. -/
theorem joint (tree : Tree γ F) (ord : Walks w w') (A : Finset ((α × α) × γ)) :
    ∃ B : Finset ((α × α) × γ), B.card ≤ A.card * (2*(F+1)) ∧
      ∀ e a b, (e,a) ∈ A → (e,b) ∈ A → ∀ u v, u ≤ v → w a ≤ w v → w' b ≤ w' v →
        (∃ d, (e,d) ∈ B ∧ u ≤ d ∧ d ≤ v) ∨
        (∃ d, (e,d) ∈ B ∧ d ≤ u ∧ (w a < w d ∨ w' b < w' d)) := by
  let L := fun e => (cl A Prod.fst e).image Prod.snd
  choose T size use₀ using fun e => junctions (δ:=τ) tree (L e)
  let H := fun e => (T e).image (Prod.mk e)
  let P := A.image Prod.fst
  refine ⟨P.biUnion H,?_,?_⟩
  · have cost : ∑ e ∈ P, (L e).card = A.card := by
      unfold P L
      rw [sum_classes]
      exact card_image_of_injective _ (fun _ _ h => h)
    refine card_biUnion_le.trans ?_
    rw [←cost,sum_mul]
    exact sum_le_sum fun e _ => card_image_le.trans (size e)
  intro e a b x y u v l r s
  have take (c) (m : (e,c) ∈ A) : c ∈ L e :=
    mem_image.mpr ⟨(e,c),mem_cl.mpr ⟨m,rfl⟩,rfl⟩
  have keep (d) (m : d ∈ T e) : (e,d) ∈ P.biUnion H :=
    mem_biUnion.mpr ⟨e,mem_image_of_mem Prod.fst x,mem_image_of_mem _ m⟩
  rcases use₀ e a (take _ x) b (take _ y) u v l ord r s with ⟨d,m,t⟩|⟨d,m,t⟩
  · exact .inl ⟨_,keep d m,t⟩
  exact .inr ⟨_,keep d m,t⟩

/-- Preserve which traversal supplies a live direction. It is
available on a whole order interval in that traversal. -/
def ListAt (I : Finset ι) (p q : ι → γ) (e : ι → α × α) (w w' : γ → τ)
    (H : Finset ((α × α) × γ)) (out out' : τ → α → Finset α) :=
  ∀ i ∈ I, ∃ d, (e i,d) ∈ H ∧ ((p i ≤ d ∧ d ≤ q i) ∨
    (d ≤ p i ∧ (Send out (w d) (w d) (w (q i)) (e i) ∨
               Send out' (w' d) (w' d) (w' (q i)) (e i))))

theorem together (tree : Tree γ F) (ord : Walks w w') (low : ∀ i ∈ I, p i ≤ q i)
    (a : Scan I p q e w A out) (b : Scan I p q e w' B out') :
    ∃ H, H.card ≤ (A.card + B.card) * (2*(F+1)) ∧ ListAt I p q e w w' H out out' := by
  obtain ⟨H,z,g⟩ := joint tree ord (A ∪ B)
  refine ⟨H,z.trans (Nat.mul_le_mul_right _ (card_union_le _ _)),?_⟩
  intro i m
  obtain ⟨u,n,s,f⟩ := a _ m
  obtain ⟨v,l,t,h⟩ := b _ m
  rcases g (e i) u v (mem_union_left _ n) (mem_union_right _ l) _ _ (low _ m) s t with
    ⟨d,y,r⟩|⟨d,y,r,j⟩
  · exact ⟨d,y,.inl r⟩
  refine ⟨d,y,.inr ⟨r,?_⟩⟩
  rcases j with k|k
  · obtain ⟨_,c,read⟩ := f (k.trans_le (ord.left.mono r))
    exact .inl ⟨le_rfl,c,fun _ l z => read _ (k.le.trans l) z⟩
  obtain ⟨_,c,read⟩ := h (k.trans_le (ord.right.mono r))
  exact .inr ⟨le_rfl,c,fun _ l z => read _ (k.le.trans l) z⟩

end
end Voronoi.Lanes
