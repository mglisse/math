import Voronoi.Banded.Inside
import Voronoi.ContactOrder.Words

/-!
# At large distances only the common order matters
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

namespace Plan.Trial
variable {p : Plan S}

variable (B : p.Trial R H b K)

def start (e : Edge S) := p.height R (B.base e)
def value (e : Edge S) (k : Fin b) := p.height R (B.next e k)

theorem index_range (w : p.Wide R) (large : ∀ k, R ≤ B.A.lo k) (h : e ∈ H) (k : Fin b)
    (close : dist (B.start e) t ≤ B.A.core) :
    dist (B.value e k) t ∈ Set.Icc (B.A.lo k - 2*B.A.core) (B.A.hi k + 2*B.A.core) := by
  let x := site e false
  let u := ref (side false e)
  have f : dist (p.place R x (B.next e k)) (p.place R x u) ∈ Set.Icc (B.A.lo k) (B.A.hi k) :=
    B.range e h k false
  have n : p.idx (B.next e k) ≠ p.idx u := by
    intro eq
    rw [p.close R _ eq] at f
    exact (w.2 _ _ _).not_ge ((large k).trans f.1)
  rw [p.far w _ n] at f
  have l : dist (p.height R u) t ≤ 2*B.A.core := by
    rw [two_mul]
    exact (dist_triangle_left _ _ (B.start e)).trans
      (add_le_add ((p.low R x _ _).trans (B.near e h false)) close)
  refine ⟨sub_le_iff_le_add.mpr (f.1.trans ((dist_triangle_right _ _ t).trans
    (add_le_add le_rfl l))),(dist_triangle _ _ _).trans (add_le_add f.2 l)⟩

theorem ordered (w : p.Wide R) (sub : F ⊆ H) (f : Fin m → Fin b)
    (h : ∀ i j, i < j → ∀ e ∈ F, ∀ z ∈ F, B.value e (f i) < B.value z (f j)) :
    Many (F.image labels) (contract p.group (occurrences S.M)) m := by
  choose v a u using fun q : ↥(F.image labels) => mem_image.mp q.property
  refine ⟨fun i q => p.idx (B.next (v q) (f i)),?_,?_⟩
  · intro i q
    apply mem_image.mpr
    refine ⟨mark S (B.next (v q) (f i)),?_,rfl⟩
    rw [← u q]
    have l := B.later _ (sub (a q)) (f i)
    exact mem_occurrences.mpr ⟨real_pair l,mem_pairs.mp l⟩
  intro i j l e z
  exact p.monotone w (h _ _ l _ (a e) _ (a z))

theorem gap (o : 16 ≤ K) {i j : Fin b} (r : i < j) :
    B.A.hi i + 2*B.A.core < B.A.lo j - 2*B.A.core := by
  have y := B.A.lo_pos i
  have u := B.A.valid i
  linarith only [B.A.core_pos,y,u,B.A.near i,B.A.gaps r,
    mul_le_mul_of_nonneg_right o B.A.core_pos.le,
    mul_le_mul_of_nonneg_right o (y.le.trans u)]

end Plan.Trial

end
end Voronoi.Banded
