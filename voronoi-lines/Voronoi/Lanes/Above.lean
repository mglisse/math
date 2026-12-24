import Voronoi.Lanes.Below

/-!
# A common name determines the nearest recorded ancestor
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

def count (I : Finset ι) (e : ι → α × α) (r q : ι → γ) (w : γ → τ) (i : ι) :=
  Depths.number ((cl I e (e i)).image r) w (q i)

theorem count_runs (ord : Traversal w) (I : Finset ι)
    (e : ι → α × α) (r q : ι → γ) :
    RunsOf I (w ∘ q) e (count I e r q w) := by
  intro i _ j _ v _ h k z t l
  unfold count at z ⊢
  rw [←h] at z
  rw [k]
  exact Depths.consecutive ord t l z

theorem count_cost (I : Finset ι) (e : ι → α × α) (r q : ι → γ) (w : γ → τ) :
    units I e (count I e r q w) ≤ 3*units I e r := by
  rw [sum_units,sum_units,mul_sum]
  refine sum_le_sum fun x m => ?_
  let f := fun y => Depths.number ((cl I e y).image r) w
  have z : ((cl I e x).image q).image (f x) = (cl I e x).image (count I e r q w) :=
    (fiber_key I e q f x).symm
  have b := card_pos.mpr ((cl_image m).image r)
  rw [←z]
  exact (Depths.numbered _ _ _).trans (by omega)

theorem known (ord : Traversal w) (mi : i ∈ I) (same : e i = e j)
    (z : count I e r q w i = count I e r q w j) (used : r i ≤ q i) : r i ≤ q j := by
  unfold count at z
  rw [←same] at z
  exact (Depths.fixed ord z (mem_image_of_mem r (Tickets.self _ mi))).mp used

def Nearest (I : Finset ι) (e : ι → α × α) (r q : ι → γ) :=
  (∀ i ∈ I, r i ≤ q i) ∧
  ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → e i = e j → r i ≤ q j → r i ≤ r j

/-- Used for both the fine order within a coarse cell and the
coarse order below a given short record. -/
theorem nearest (ord : Traversal w) (a : Nearest I e r q)
    (mi : i ∈ I) (mj : j ∈ I) (same : e i = e j)
    (z : count I e r q w i = count I e r q w j) : r i = r j :=
  le_antisymm (a.2 mi mj same (known ord mi same z (a.1 _ mi)))
    (a.2 mj mi same.symm (known ord mj same.symm z.symm (a.1 _ mj)))

/-- Move a given record to the nearest listed ancestor of the
request. This only shortens the upper path. -/
theorem adjust (tree : Tree γ F) (e : ι → α × α)
    (top : ∀ i ∈ I, r i ≤ q i) :
    ∃ r', Nearest I e r' q ∧ (∀ i ∈ I, r i ≤ r' i) ∧ units I e r' ≤ units I e r := by
  let L := fun i => ((cl I e (e i)).image r).filter (· ≤ q i)
  have pick (i : ι) : ∃ v, i ∈ I → v ∈ L i ∧ ∀ u ∈ L i, u ≤ v := by
    by_cases m : i ∈ I
    · have a : r i ∈ L i := mem_filter.mpr
        ⟨mem_image_of_mem r (Tickets.self _ m),top i m⟩
      obtain ⟨v,u,g⟩ := exists_maximal (show (L i).Nonempty from ⟨_,a⟩)
      exact ⟨v,fun _ => ⟨u,fun x b =>
        (tree.chain (mem_filter.mp b).2 (mem_filter.mp u).2).elim id (g b)⟩⟩
    exact ⟨r i,fun n => (m n).elim⟩
  choose r' b using pick
  have actual (i) (m : i ∈ I) := (mem_filter.mp (b i m).1).1
  refine ⟨r',⟨fun i m => (mem_filter.mp (b i m).1).2,?_⟩,
    fun i m => (b i m).2 _ (mem_filter.mpr
      ⟨mem_image_of_mem r (Tickets.self _ m),top i m⟩),?_⟩
  · intro i m j n h v
    exact (b j n).2 _ (mem_filter.mpr ⟨by rw [←h]; exact actual i m,v⟩)
  apply card_le_card
  intro x m
  obtain ⟨i,u,rfl⟩ := mem_image.mp m
  obtain ⟨j,l,g⟩ := mem_image.mp (actual i u)
  exact mem_image.mpr ⟨j,(mem_cl.mp l).1,Prod.ext (mem_cl.mp l).2 g⟩

end
end Voronoi.Lanes
