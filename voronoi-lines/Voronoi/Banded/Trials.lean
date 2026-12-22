import Voronoi.Banded.Position
import Voronoi.ContactOrder.Count

/-!
# The common list of witnesses before deciding which scale to use
-/

namespace Voronoi.Banded

open Finset Exponent Exponent.Count Nearest Budget Endpoint Timeline ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r δ η : ℝ}
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}
variable {g : Finset S.label → ℕ} {scale : ℕ → ℝ}

namespace Plan
variable (p : Plan S) {u v : Time S}

/-- A list of times, including one preliminary observation on each edge. -/
structure Trial (R : ℝ) (H : Finset (Edge S)) (b : ℕ) (K : ℝ) where
  A : Annuli b K
  base : Edge S → Time S
  next : Edge S → Fin b → Time S
  core : ∀ z ∈ H, base z ∈ pairs S (labels z)
  later : ∀ z ∈ H, ∀ k, next z k ∈ pairs S (labels z)
  near : ∀ z ∈ H, ∀ a, lengthAt (p.place R) z (base z) a ≤ A.core
  range : ∀ z ∈ H, ∀ k a, lengthAt (p.place R) z (next z k) a ∈ Set.Icc (A.lo k) (A.hi k)

theorem trials (U : Annuli b K) (z : ∀ e ∈ H, Witnessed (p.place R) (pairs S) U e) :
    ∃ B : p.Trial R H b K, B.A = U := by
  choose! c a l using fun e h => (z e h).1
  choose! w q r using fun e h k => (z e h).2 k
  exact ⟨⟨U,c,w,a,q,l,r⟩,rfl⟩

namespace Trial

variable {p} (B : p.Trial R H b K)

def select (f : Fin m → Fin b) (h : StrictMono f) (small : s ≤ K) : p.Trial R H m s where
  A := ⟨B.A.core, B.A.lo ∘ f, B.A.hi ∘ f, B.A.core_pos,
    fun k => B.A.lo_pos (f k),fun k => B.A.valid (f k),
    fun k => (mul_le_mul_of_nonneg_right small B.A.core_pos.le).trans (B.A.near (f k)),
    fun k _ l => (mul_le_mul_of_nonneg_right small
      ((B.A.lo_pos (f k)).le.trans (B.A.valid (f k)))).trans (B.A.gaps (h l))⟩
  base := B.base
  next := fun z k => B.next z (f k)
  core := B.core
  later := fun _ h _ => B.later _ h _
  near := B.near
  range := fun _ m k => B.range _ m (f k)

theorem same_end (h : e ∈ H) (l : z ∈ H) (q : side a e = side a z) :
    dist (p.place R (site e a) (B.base e)) (p.place R (site e a) (B.base z)) ≤ 2*B.A.core := by
  have t (w : Edge S) (m : w ∈ H) :
      dist (p.place R (site w a) (B.base w)) (p.place R (site w a) (ref (side a w))) ≤ B.A.core := by
    cases a <;> exact B.near w m _
  have f := t e h
  have g : site e a = site z a := by rw [site,site,q]
  rw [g,q] at f
  rw [g,two_mul]
  exact (dist_triangle_right _ _ _).trans (add_le_add f (t z l))

theorem next_dist (h : e ∈ H) (k : Fin b) (a : Bool) :
    dist (p.place R (site e a) (B.next e k)) (p.place R (site e a) (B.base e)) ∈
      Set.Icc (B.A.lo k-B.A.core) (B.A.hi k+B.A.core) := by
  have near :
      dist (p.place R (site e a) (B.base e)) (p.place R (site e a) (ref (side a e))) ≤ B.A.core := by
    cases a <;> exact B.near e h _
  have later :
      dist (p.place R (site e a) (B.next e k)) (p.place R (site e a) (ref (side a e))) ∈
        Set.Icc (B.A.lo k) (B.A.hi k) := by
    cases a <;> exact B.range e h k _
  refine ⟨?_,(dist_triangle_right _ _ _).trans (add_le_add later.2 near)⟩
  exact sub_le_iff_le_add.mpr (later.1.trans ((dist_triangle _ _ _).trans
    (add_le_add le_rfl near)))

end Trial

end Plan

end
end Voronoi.Banded
