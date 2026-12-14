import Voronoi.Log.Records

/-!
# One annulus from each fixed-length block of paid steps
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
variable [DecidableEq α] {V : Finset α} {M : Finset ι}
variable {q h m L B R b d : ℕ} {p : Hierarchy ι β B m} {A : α × α → Finset ι}

namespace Path

def index (j : Fin b) (t : Fin k) : Fin (b*k) :=
  ⟨j.rev.val*k+t.val,by
    have le := Nat.mul_le_mul_right k j.rev.isLt
    rw [Nat.succ_mul] at le
    omega⟩

theorem increasing (j : Fin b) : StrictMono (index (k:=k) j) :=
  fun _ _ h => Nat.add_lt_add_left (Fin.lt_def.mp h) _

theorem reversed {i j : Fin b} (lt : i < j) (t u : Fin k) :
    index j t < index i u := by
  have le := Nat.mul_le_mul_right k (Fin.rev_lt_rev.mpr lt : j.rev.val + 1 ≤ i.rev.val)
  rw [Nat.succ_mul] at le
  change j.rev.val*k+t.val < i.rev.val*k+u.val
  exact lt_of_lt_of_le ((Nat.add_lt_add_left t.isLt _).trans_le le) (Nat.le_add_right _ _)

variable {E : Type} [MetricSpace E] {p : Hierarchy ι E B m} {K : ℝ} {f : ι → E} {D : ℕ}

theorem spatial_program (v : Halving p) (pk : 0 < K) (pack : Spatial.Packing E (4*K+2) D)
    (adapted : Budget.Adapted p M f h) (active : ∀ e, A e ⊆ M)
    (test : ∀ i ∈ M, ∀ a : Annuli b K, Sparse V (a.record A f i) q L) :
    Nonempty (Program V A p.traces (α → α → Prop) q h
      (h^(b*(D*2+1))*L) B 1 (b*(D*2+1))) := by
  refine records (fun e => v.rule (A e)) adapted.height active ?_
  intro i hi d big T size sub
  let r := fun e => v.rule (A e)
  let t (j : Fin b) (u : Fin (D*2+1)) := steps T size (index j u)
  have mem (j u) : t j u ∈ T := step_mem _ _ _
  have lt (j u) : t j u < d := mem_range.mp (sub (mem j u))
  let lo (j : Fin b) := Spatial.lower p K i (t j (Fin.last (D*2)))
  let up (j : Fin b) := Spatial.upper p i (t j 0)
  have hits {x y : α} (g : Records r i d T x y) (j : Fin b) :
      ∃ k ∈ A (x,y), dist (f k) (f i) ∈ Set.Icc (lo j) (up j) := by
    obtain ⟨k,hk,h⟩ := v.witness (M:=A (x,y)) (i:=i) pack pk (t j)
      ((steps T size).strictMono.comp (increasing j)) (fun u => g.2 _ (mem j u))
    refine ⟨k,hk,?_⟩
    rw [← adapted.agrees i hi,← adapted.agrees k (active _ hk)]
    exact h
  by_cases used : ∃ x y, Records r i d T x y
  case neg => exact Sparse.empty fun x y g => used ⟨x,y,g⟩
  obtain ⟨x,y,g⟩ := used
  let a : Annuli b K :=
    { core := Spatial.width (p.node d i)
      lo := lo
      hi := up
      core_pos := Spatial.positive big
      lo_pos := fun j => mul_pos pk (Spatial.positive (p.large_before big (lt j _)))
      valid := fun j => by
        obtain ⟨_,_,u,w⟩ := hits g j
        exact u.trans w
      near := fun j => mul_le_mul_of_nonneg_left (Spatial.monotone (p.nested (lt j _) i)) pk.le
      gaps := fun _ _ e => Spatial.separated p i pk.le
        ((steps T size).strictMono (reversed e _ _)) }
  refine (test i hi a).mono ?_
  intro u w z
  obtain ⟨j,hj,eq⟩ := z.1
  refine ⟨⟨j,hj,?_⟩,hits z⟩
  rw [← adapted.agrees i hi,← adapted.agrees j (active _ hj)]
  exact Spatial.dist_le (eq.symm ▸ (p.inside d j).2) (p.inside d i).2

end Path

end Voronoi.Log
