import Voronoi.Origins.Balance

/-!
# Taking one class in a bounded partition
-/

namespace Voronoi.Sight

open Origins Revisits Fine Depot Finset Timeline Tickets Branches Lanes
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q r s : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {w w' : γ → τ} {a : Trio ι α}
variable {b n D K L h m F N : ℕ}
variable {R : ι → ι → Prop} {G : ι → Prop} {d t : ι → γ}
variable {g : ι → ν} {u : ι → δ}
open Repetition
variable [Fintype α]

/-- Keep any subfamily with the requisite fraction of the marks.
The empty family needs no auxiliary tree. -/
def Select (I : Finset ι) (N : ℕ) (P : Finset ι → Prop) :=
  I = ∅ ∨ ∃ J ⊆ I, J.Nonempty ∧ I.card ≤ J.card*N ∧ P J

variable {P Q : Finset ι → Prop}

theorem Select.one (p : P I) (a : 1 ≤ N) : Select I N P := by
  rcases I.eq_empty_or_nonempty with z|n
  · exact .inl z
  exact .inr ⟨I,Subset.rfl,n,by simpa using Nat.mul_le_mul_left I.card a,p⟩

theorem Select.pay (v : Select I N P)
    (bound : ∀ J ⊆ I, J.Nonempty → P J → J.card ≤ m) : I.card ≤ m*N := by
  rcases v with y|⟨J,j,n,f,u⟩
  · simp [y]
  exact f.trans (Nat.mul_le_mul_right _ (bound _ j n u))

theorem Select.map (v : Select I N P)
    (f : ∀ J ⊆ I, J.Nonempty → P J → Q J) : Select I N Q := by
  rcases v with y|⟨J,j,n,p,u⟩
  · exact .inl y
  exact .inr ⟨J,j,n,p,f _ j n u⟩

theorem Select.mono (v : Select I N P) (size : N ≤ m) : Select I m P := by
  rcases v with y|⟨J,j,n,p,u⟩
  · exact .inl y
  exact .inr ⟨J,j,n,p.trans (Nat.mul_le_mul_left _ size),u⟩

theorem Select.next (v : Select I N P)
    (f : ∀ J ⊆ I, J.Nonempty → P J → Select J m Q) : Select I (m*N) Q := by
  rcases v with y|⟨J,j,n,p,u⟩
  · exact .inl y
  obtain y|⟨H,z,o,x,f⟩ := f _ j n u
  · exact (n.ne_empty y).elim
  exact .inr ⟨H,z.trans j,o,(p.trans (Nat.mul_le_mul_right _ x)).trans_eq (mul_assoc ..),f⟩

theorem select [DecidableEq β] (n : (I.image f).card ≤ N)
    (u : ∀ J ⊆ I, J.Nonempty → (∀ i ∈ J, ∀ j ∈ J, f i = f j) → P J) : Select I N P := by
  rcases I.eq_empty_or_nonempty with z|l
  · exact .inl z
  obtain ⟨x,m,b⟩ := exists_max_image (I.image f) (fun v => (cl I f v).card) (l.image f)
  have a := cl_image m
  have v := cl_sub I f x
  refine .inr ⟨_,v,a,?_,u _ v a (fun _ i _ j => (mem_cl.mp i).2.trans (mem_cl.mp j).2.symm)⟩
  rw [cl_total I f]
  exact (sum_le_sum b).trans (by simpa [mul_comm] using Nat.mul_le_mul_right (cl I f x).card n)

end
end Voronoi.Sight
