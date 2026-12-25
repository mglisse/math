import Voronoi.LocalFaces.Patch

/-!
# Choosing a common side without a common frame
-/

namespace Voronoi.LocalFaces

open Finset Exponent Exponent.Nearest Departure Arena Timeline
open scoped Classical
noncomputable section

variable {f : Frame R3} {α β : ℝ} {X Y N T P Q : R3}
variable {ι : Type} {E V : Finset ι} {u v : ι → Site R3} {A B : ι}
variable {n m k : ℕ} {Y₀ : Fin n → ι → R3} {d : Fin n → ι → ℝ}
variable {i j : Fin n} {t : Fin m ↪o Fin n}

variable {F : Fin (n+1) → ι → R3} {g : Fin (n+1) → ι → ℝ}

def count := (mesh R3 1 (by norm_num : (0:ℝ) < 1)).choose

def code (F : Fin (n+1) → ι → R3) (A : ι) (i : Fin n) : Fin count :=
  (mesh R3 1 (by norm_num : (0:ℝ) < 1)).choose_spec.choose (point F 0 i.succ A)

def indices (t : Fin m ↪o Fin n) : Fin m ↪o Fin (n+1) :=
  OrderEmbedding.ofStrictMono (fun i => (t i).succ) fun _ _ h =>
    Fin.succ_lt_succ_iff.mpr (t.strictMono h)

theorem read (p : Vane.Panel E f u v F g) (a : A ∈ E) (b : B ∈ E)
    (x : code F A i = code F B j) : Vane.face f (F i.succ A) = Vane.face f (F j.succ B) := by
  have r := turn p (Fin.succ_pos i) a
  have q := turn p (Fin.succ_pos j) b
  exact same r.2 q.2
    ((mesh R3 1 (by norm_num : (0:ℝ) < 1)).choose_spec.choose_spec _ _ r.1.le q.1.le x)

theorem ready (p : Vane.Panel E f u v F g) (h : E.Nonempty)
    (t : Fin (m+1) ↪o Fin n)
    (x : ∀ A ∈ E, ∀ B ∈ E, ∀ i j, code F A (t i) = code F B (t j)) :
    ∃ b l z, Vane.Ready E b l z u v (F ∘ indices t) (g ∘ indices t) := by
  obtain ⟨A,a⟩ := h
  obtain ⟨l,z,r⟩ := (p.sub Subset.rfl (indices t)).ready (σ:=Vane.face f (F (t 0).succ A))
    ⟨A,a⟩ (fun i _ w => read p w a (x _ w _ a i 0))
  exact ⟨_,l,z,r⟩

end
end Voronoi.LocalFaces
