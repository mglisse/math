import Voronoi.Revisits.Free

/-!
# Disjoint ranges of H exclude two recurring names
-/

namespace Voronoi.Revisits

open Fine Depot Finset Timeline Tickets Branches Lanes
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q r s : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {w w' : γ → τ} {a : Trio ι α}
variable {b n D K L h m F N : ℕ}
variable {R : ι → ι → Prop} {G : ι → Prop} {d t : ι → γ}
variable [PartialOrder γ] [LinearOrder τ]
variable [LinearOrder δ] {y : ι → τ} {H W : ι → δ}

/-- Times increase along a branch from larger to smaller cells.
At any later time of the same name the scale is below the earlier H,
unless there has been a return. -/
structure Times (I : Finset ι) (e : ι → α × α) (k : ι → κ) (y : ι → τ)
    (H W : ι → δ) (R : ι → ι → Prop) : Prop where
  low : ∀ i ∈ I, H i ≤ W i
  desc : ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → e i = e j → y i < y j → W j ≤ W i
  gap : ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → e i = e j → y i < y j → k i = k j →
    ¬ R i j → ¬ R j i → W j < H i
  apart : ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → ∀ ⦃u⦄, u ∈ I → ∀ ⦃v⦄, v ∈ I →
    e i = e j → e i = e u → e i = e v → k i = k u → k j = k v →
    H v < H i → H u < H j → k i = k j

theorem Times.sub (z : Times I e k y H W R) (u : J ⊆ I) : Times J e k y H W R :=
  ⟨fun _ m => z.low _ (u m),fun _ m _ n => z.desc (u m) (u n),
    fun _ m _ n => z.gap (u m) (u n),fun _ m _ n _ l _ p =>
      z.apart (u m) (u n) (u l) (u p)⟩

/-- Only three positions in each list are needed. -/
theorem Times.unique (z : Times I e k y H W R) (free : Free I R) (big : 3 ≤ b) :
    Tickets.Unique I y e k b := by
  intro r s x a c h l order
  let i : Fin b := ⟨0,by omega⟩
  let j : Fin b := ⟨1,by omega⟩
  let t : Fin b := ⟨2,by omega⟩
  have g := order i j (by exact Nat.lt_succ_self _)
  have f := order j t (by exact Nat.lt_succ_self _)
  have cross {u v w : ι} (a : u ∈ I) (b : v ∈ I) (c : w ∈ I)
      (r : e u = e v) (s : e v = e w) (k₀ : k u = k v)
      (l : y u < y v) (m : y v < y w) : H w < H u :=
    ((z.low w c).trans (z.desc b c s m)).trans_lt
      (z.gap a b r l k₀ (free a b) (free b a))
  have g₁ := max_lt_iff.mp g
  have f₁ := max_lt_iff.mp f
  rw [← (h i).2.2,← (l i).2.2]
  apply z.apart (h i).1 (l i).1 (h t).1 (l t).1
    ((h i).2.1.trans (l i).2.1.symm) ((h i).2.1.trans (h t).2.1.symm)
    ((h i).2.1.trans (l t).2.1.symm) ((h i).2.2.trans (h t).2.2.symm)
    ((l i).2.2.trans (l t).2.2.symm)
  · exact cross (h i).1 (h j).1 (l t).1 ((h i).2.1.trans (h j).2.1.symm)
      ((h j).2.1.trans (l t).2.1.symm) ((h i).2.2.trans (h j).2.2.symm)
      (lt_min_iff.mp g₁.1).1 (lt_min_iff.mp f₁.1).2
  exact cross (l i).1 (l j).1 (h t).1 ((l i).2.1.trans (l j).2.1.symm)
    ((l j).2.1.trans (h t).2.1.symm) ((l i).2.2.trans (l j).2.2.symm)
    (lt_min_iff.mp g₁.2).2 (lt_min_iff.mp f₁.2).1

end
end Voronoi.Revisits
