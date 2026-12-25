import Voronoi.LocalKeys.Scaling

/-!
# Grouping a graph by an attribute of its core
-/

namespace Voronoi.LocalKeys

open Finset Exponent Exponent.Count StarTriples Compression Towers
open scoped Classical
noncomputable section

variable {α β γ Z : Type} [LinearOrder α]
variable {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {M N : Finset (Finset α)} {i j : Finset α}
variable {n m b c h k L J D : ℕ} {a : Bool} {K G R t : ℝ}
variable {U Y : Type} {p q : Finset α → U} {w : Finset α → Y}
variable {T : Rows α Z n}

theorem together (f : Z → γ)
    (same : ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z → f e = f z)
    (pay : ∀ F ⊆ E, F.Nonempty → (∀ e ∈ F, ∀ w ∈ F, f e = f w) → ThinAt V F J) :
    ThinAt V E J := by
  rw [← Nat.mul_one J]
  refine ThinCodes.by_code f ?_ pay
  intro a x
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨e,m,r,rfl⟩ := ThinCodes.occurs hi
  obtain ⟨z,l,s,rfl⟩ := ThinCodes.occurs hj
  exact same a _ m _ l (r.trans s.symm)

def first (b c : ℕ) : Fin b ↪o Fin (b+c) := Fin.castLEOrderEmb (by omega)
def last (b c : ℕ) : Fin c ↪o Fin (b+c) :=
  OrderEmbedding.ofStrictMono (fun t => ⟨b+t.val,by omega⟩)
    (fun _ _ lt => Nat.add_lt_add_left lt _)

theorem before (i : Fin b) (j : Fin c) : first b c i < last b c j := by
  change i.val < b+j.val
  omega

variable [MetricSpace U] [MetricSpace Y]

def both (p : Finset α → U) (w : Finset α → Y) := fun i => (p i,w i)

omit [LinearOrder α] in
theorem tiny (sep : ∀ i j, p i ≠ p j → R ≤ dist (p i) (p j))
    (d : dist (both p w i) (both p w j) < R) : p i = p j :=
  Classical.byContradiction fun e => d.not_ge ((sep _ _ e).trans (le_max_left ..))

end
end Voronoi.LocalKeys
