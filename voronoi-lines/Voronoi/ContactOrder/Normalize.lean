import Voronoi.ContactOrder.Lists

/-!
# Changing the radii of the annuli to actual displacements
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r u v : ℝ}
open Endpoint Timeline
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}

def refAt (z : Edge S) (a : Bool) := position S (site z a) (ref (side a z))

theorem visited {c : Time S} (p : c ∈ pairs S (labels z)) : visits z (mark S c) :=
  hit (.inl p)

theorem measured_at {c : Time S} (p : c ∈ pairs S (labels z)) (a : Bool) :
    lengthAt (position S) z c a = dist (point S (site z a) (mark S c)) (refAt z a) := by
  have t := pos_eq ((visited p).inc a)
  cases a <;> unfold lengthAt refAt <;> exact congrArg (dist · _) t

def enlarge (p : 1 ≤ K) (A : Annuli b (16*K)) : Annuli b K where
  core := 2*A.core
  lo k := A.lo k/2
  hi k := 6*A.hi k
  core_pos := mul_pos (by norm_num) A.core_pos
  lo_pos k := half_pos (A.lo_pos k)
  valid k := by linarith only [A.lo_pos k,A.valid k]
  near k := by linarith only [A.near k,A.core_pos,mul_le_mul_of_nonneg_right p A.core_pos.le]
  gaps := by
    intro k j lt
    linarith only [A.gaps lt,(A.lo_pos k).trans_le (A.valid k),mul_le_mul_of_nonneg_right p ((A.lo_pos k).le.trans (A.valid k))]

theorem make_lists (p : 1 ≤ K) (s : band S) (A : Annuli b (16*K)) (d : Copies H L)
    (w : ∀ z ∈ H, Witnessed (position S) (pairs S) A z) :
    ∃ P : ListData S b K, P.Valid H L := by
  choose! c hc near using fun z m => (w z m).1
  choose! u hu inside using fun z m k => (w z m).2 k
  let P : ListData S b K :=
    ⟨enlarge p A,fun z => mark S (c z),fun z k => mark S (u z k)⟩
  have core (z) (m : z ∈ H) (a) :
      dist (point S (site z a) (P.base z)) (refAt z a) ≤ A.core :=
    (measured_at (hc z m) a).symm.le.trans (near _ m a)
  refine ⟨P,s,d,fun z m => visited (hc z m),fun z m k => visited (hu z m k),?_,?_⟩
  · intro a z m e r eq
    have same : refAt z a = refAt e a := by rw [refAt,refAt,site,site,eq]
    have l := core z m a
    rw [same] at l
    change _ ≤ 2*A.core
    exact (dist_triangle_right _ _ _).trans ((add_le_add l (core e r a)).trans_eq (two_mul _).symm)
  · intro z m k a
    have v := inside z m k a
    rw [measured_at (hu z m k)] at v
    have sm : 2*A.core ≤ A.lo k := by
      linarith only [A.near k,A.core_pos,mul_le_mul_of_nonneg_right p A.core_pos.le]
    let q := point S (site z a)
    let X := q (P.next z k)
    let Y := q (P.base z)
    let Z := refAt z a
    have l : dist Y Z ≤ A.core := core z m a
    have r : dist X Z ∈ Set.Icc (A.lo k) (A.hi k) := v
    obtain ⟨x,y⟩ := measured (real_pair (hc z m)) (real_pair (hu z m k)) (site z a) s
    refine ⟨le_trans ?_ x,y.trans ?_⟩
    · change A.lo k/2 ≤ dist X Y
      linarith only [l,r.1,sm,dist_triangle X Y Z]
    · change 3*dist X Y ≤ 6*A.hi k
      linarith only [l,r.2,sm,A.valid k,A.core_pos,dist_triangle_right X Y Z]

end
end Voronoi.ContactOrder
