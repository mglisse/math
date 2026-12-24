import Voronoi.Lanes.Offer
import Voronoi.Depths.Above

/-!
# Paying for names using records below the request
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

variable [PartialOrder γ] [LinearOrder τ] {r d : ι → γ}

/-- Use all the original records of this pair lying below the
current node as its name. -/
def key (I : Finset ι) (e : ι → α × α) (r q : ι → γ) (i : ι) :=
  Depths.name ((cl I e (e i)).image r) ∅ (q i)

theorem present (h : ∀ i ∈ I, q i ≤ r i) (e : ι → α × α) (m : i ∈ I) :
    (r i,false) ∈ key I e r q i :=
  Depths.below.mpr ⟨mem_image_of_mem _ (Tickets.self e m),h i m⟩

theorem shared (h : ∀ i ∈ I, q i ≤ r i) (m : i ∈ I)
    (b : key I e r q i = key I e r q j) : q j ≤ r i :=
  (Depths.below.mp (b.subset (present h e m))).2

theorem path (tree : Tree γ F) (ord : Traversal w)
    (h : ∀ i ∈ I, q i ≤ r i) (m : i ∈ I) (same : e i = e j)
    (b : key I e r q i = key I e r q j) (t : w (q i) ≤ w (q j)) : q i ≤ q j := by
  unfold key at b
  rw [←same] at b
  exact Depths.forward tree ord b ⟨_,present h e m⟩ t

theorem runs (tree : Tree γ F) (ord : Traversal w)
    (h : ∀ i ∈ I, q i ≤ r i) (e : ι → α × α) :
    RunsOf I (w ∘ q) e (key I e r q) := by
  intro i m j _ u n eq f b l y
  have v := present h e n
  unfold key at v b ⊢
  rw [←eq] at b
  rw [f] at v ⊢
  exact Depths.between tree ord b ⟨_,present h e m⟩ ⟨_,v⟩ l y

/-- Use a fiber sum even when the key is itself a finite set. -/
theorem sum_units [DecidableEq κ] (I : Finset ι) (e : ι → α × α) (k : ι → κ) :
    units I e k = ∑ x ∈ I.image e, ((cl I e x).image k).card := by
  rw [sum_classes]
  unfold units
  congr 2
  exact Subsingleton.elim _ _

omit [PartialOrder γ] in
/-- An image over a fiber can use a function specific to that fiber. -/
theorem fiber_key [DecidableEq β] (I : Finset ι) (e : ι → α × α) (q : ι → γ)
    (f : α × α → γ → β) (x : α × α) :
    (cl I e x).image (fun i => f (e i) (q i)) =
      ((cl I e x).image q).image (f x) := by
  rw [image_image]
  exact image_congr (fun _ m => by rw [(mem_cl.mp m).2]; rfl)

theorem cheap [Fintype γ] (tree : Tree γ F)
    (h : ∀ i ∈ I, q i ≤ r i) (e : ι → α × α) :
    units I e (key I e r q) ≤ 2*units I e r := by
  rw [sum_units,sum_units,mul_sum]
  refine sum_le_sum fun x _ => ?_
  let f := fun y => Depths.name ((cl I e y).image r) ∅
  have z : ((cl I e x).image q).image (f x) = (cl I e x).image (key I e r q) :=
    (fiber_key I e q f x).symm
  have p (v) (l : v ∈ (cl I e x).image q) : (f x v).Nonempty := by
    obtain ⟨i,m,rfl⟩ := mem_image.mp l
    exact ⟨_,Depths.below.mpr ⟨mem_image_of_mem r m,h _ (mem_cl.mp m).1⟩⟩
  rw [← z]
  exact (Depths.few tree p).trans_eq (by simp)

end
end Voronoi.Lanes
