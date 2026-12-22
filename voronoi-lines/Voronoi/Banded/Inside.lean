import Voronoi.Banded.Trials
import Voronoi.ContactOrder.Ratio

/-!
# The observations at small distances stay in a single group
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

variable (B : p.Trial R H b (16*K))

def groupOf (e : Edge S) := p.idx (B.base e)

def package (n : ℕ) (u : 1 ≤ K) : ListData (p.block n) b K where
  A := enlarge u B.A
  base z := mark S (B.base z)
  next z k := mark S (B.next z k)

theorem together (u : 1 ≤ K) (w : p.Wide R) (lo : ∀ k, 2*B.A.hi k < R)
    (h : e ∈ H) (k) : p.idx (B.next e k) = B.groupOf e := by
  apply p.same (x:=site e false) w
  refine lt_of_le_of_lt (B.next_dist h k false).2 ?_
  linarith only [B.A.core_pos,B.A.near k,B.A.valid k,lo k,
    mul_le_mul_of_nonneg_right u B.A.core_pos.le]

theorem check (u : 1 ≤ K) (w : p.Wide R) (lo : ∀ k, 2*B.A.hi k < R)
    (c : Copies H L) (sub : F ⊆ H) (eq : ∀ e ∈ F, B.groupOf e = n) :
    (B.package n u).Valid F L := by
  have base (z) (m : z ∈ F) : visits z (mark S (B.base z)) := visited (B.core z (sub m))
  have later (z) (m : z ∈ F) (k) : visits z (mark S (B.next z k)) := visited (B.later _ (sub m) k)
  have past (z) (m : z ∈ F) (k) : p.idx (B.next z k) = n :=
    (B.together u w lo (sub m) k).trans (eq z m)
  refine ⟨p.single _,fewer c sub,fun z m => p.holds (base z m) (eq _ m),
    fun z m k => p.holds (later z m k) (past z m k),?_,?_⟩
  · intro a z m e r same
    have d := B.same_end (sub m) (sub r) same
    have g : site z a = site e a := by rw [site,site,same]
    have io : p.idx (B.base z) = p.idx (B.base e) := (eq z m).trans (eq e r).symm
    rw [p.close R _ io,p.correct ((base _ m).inc a) (eq z m),
      p.correct (g.symm ▸ (base _ r).inc a) (eq e r)] at d
    rw [← g]
    exact d
  intro z m k a
  have d := B.next_dist (sub m) k a
  have io : p.idx (B.next z k) = p.idx (B.base z) := B.together u w lo (sub m) k
  rw [p.close R _ io,p.correct ((later _ m k).inc a) (past _ m k),
    p.correct ((base _ m).inc a) (eq z m)] at d
  obtain ⟨x,y⟩ := measured (S:=p.block n) (p.holds (base z m) (eq z m)).mem
    (p.holds (later z m k) (past z m k)).mem (site z a) (p.single _)
  have sm : 2*B.A.core ≤ B.A.lo k := by
    linarith only [B.A.near k,B.A.core_pos,mul_le_mul_of_nonneg_right u B.A.core_pos.le]
  exact ⟨le_trans ((show B.A.lo k/2 ≤ B.A.lo k-B.A.core by linarith only [sm]).trans d.1) x,
    y.trans ((mul_le_mul_of_nonneg_left d.2 (by norm_num : (0:ℝ) ≤ 3)).trans
      (show 3*(B.A.hi k+B.A.core) ≤ 6*B.A.hi k by linarith only [sm,B.A.core_pos,B.A.valid k]))⟩

theorem inner (u : 1 ≤ K) (w : p.Wide R) (lo : ∀ k, 2*B.A.hi k < R)
    (core : 2*B.A.core < R) (c : Copies H L)
    (test : ∀ {n : ℕ} {F : Finset (Edge S)} {P : ListData (p.block n) b K},
      P.Valid F L → Cheap F C) : Cheap H (C*(2*1)) := by
  refine by_code B.groupOf ?_ ?_
  · intro a x
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨e,m,r,rfl⟩ := occurs hi
    obtain ⟨z,l,s,rfl⟩ := occurs hj
    exact p.same w ((B.same_end m l (r.trans s.symm)).trans_lt core)
  intro F sub ne eq
  obtain ⟨z,m⟩ := ne
  exact test (n:=B.groupOf z) (P:=B.package (B.groupOf z) u) (B.check u w lo c sub (fun _ h => eq _ h _ m))

end Plan.Trial

end
end Voronoi.Banded
