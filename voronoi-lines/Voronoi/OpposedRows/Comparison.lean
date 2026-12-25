import Voronoi.OpposedRows.Step

/-!
# Choosing one copy of each physical pair in a small test
-/

namespace Voronoi.OpposedRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression Towers LocalLists StationWalks ContactOrder
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F H W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N O P Q B : R3} {t : Fin b ↪o Fin n} {σ : Bool → Bool}
variable {f : Frame R3} {I I' : Finset S.label} {l l' : S.label}

variable {R : TestGraph S 0} {z₀ : R.edge → Z}

/-- The order on the rows may be different for every tested set of
edges. This permits any choice when a physical pair occurs twice. -/
structure Represents (T : Table S Z n) (E : Finset Z) (R : TestGraph S 0)
    (z₀ : R.edge → Z) : Prop where
  mem : ∀ e, z₀ e ∈ E
  first : ∀ e, (T.l (z₀ e)).1 = R.x e
  last : ∀ e, (T.l (z₀ e)).2 = R.y e

theorem Represents.hit (c : Represents T E R z₀) (p : Seen T V E L) (i : Fin n) (e) :
    S.Hit (T.X i (z₀ e)) (R.x e) (R.y e) := by
  rw [← c.first,← c.last]
  exact p.outer _ (c.mem e) _

theorem Represents.left (c : Represents T E R z₀) (i : Fin n) (e) :
    S.Q (T.X i (z₀ e)) (R.x e) = contact T i (z₀ e) false := by
  rw [← c.first]
  rfl

theorem Represents.right (c : Represents T E R z₀) (i : Fin n) (e) :
    S.Q (T.X i (z₀ e)) (R.y e) = contact T i (z₀ e) true := by
  rw [← c.last]
  rfl

def Pairs (T : Table S Z n) (E : Finset Z) (i j : S.label) := (i,j) ∈ E.image T.l

theorem representatives (ne : r ≠ s) (c : Colors T E r s) (h : Small V E) :
    ∃ (R : TestGraph S 0) (z : R.edge → Z), Represents T E R z ∧
      ∀ i j, Pairs T E i j → R.Has i j := by
  have roles : RoleGraph S (Pairs T E) r s := by
    refine ⟨ne,?_⟩
    intro i j m
    obtain ⟨x,l,d⟩ := mem_image.mp m
    simpa only [d] using c x l
  obtain ⟨G,sub,all⟩ := TestGraph.make roles (E.image T.l) (h.used.image T.l)
    (q:=0) (card_image_le.trans h.size) (fun _ m => m)
  choose z m d using fun e => mem_image.mp (sub e)
  exact ⟨G,z,⟨m,fun e => congrArg Prod.fst (d e),fun e => congrArg Prod.snd (d e)⟩,
    fun i j v => all (i,j) v⟩

end
end Voronoi.OpposedRows
