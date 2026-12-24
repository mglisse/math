import Voronoi.Suffix.Keys

/-!
# The alternatives of a common deadline or an escaping key
-/

namespace Voronoi.Suffix

open Finset Timeline Endpoint Tickets Joint Lookup Relation
open scoped Classical
noncomputable section

variable {ι α β γ κ δ : Type} {i j k : ι} {u : ι → ℕ} {R P : ι → ι → Prop}
variable {s t L M h b C r D : ℕ} {a e : Bool} {o : Option Bool}

namespace Board
variable (f : Board ι α β γ) [Fintype ι] [Nonempty ι]

variable {f} {last : ι → ι} {color : ι → κ}

def Overlap (f : Board ι α β γ) (u : ι → ℕ) (color : ι → κ) :=
  ∀ e i j k, f.name (some e) i = f.name (some e) j → f.name none i = f.name none k →
    u i ≤ u j → u j ≤ u k → color i = color j

def Exit (f : Board ι α β γ) (u : ι → ℕ) :=
  ∀ e i j k, f.name (some e) i = f.name (some e) j → f.name none i = f.name none k →
    u i < u j → u j ≤ u k → Path u (f.near e) (u j) j k → False

theorem Latest.deadline (g : f.Latest u last) (h : f.scalar = true)
    (w : f.Overlap u color) : Deadline.Common (f.long u) last color := by
  refine ⟨?_,fun a i j r => w a i j _ (f.named.mp r) (g.name i),f.common u⟩
  intro a
  refine ⟨g.endpoint a,g.link a,?_⟩
  intro i j _ l
  rw [long,f.vert]
  exact ⟨l,(room f.far_symm).mpr (one le_rfl l (.inl h))⟩

theorem Latest.escape (g : f.Latest u last) (h : f.Exit u)
    (w : ∀ a i j, f.name (some a) i = f.name (some a) j → u i = u j → color i = color j) :
    LastLeaf.Data (f.long u) outer last color := by
  refine ⟨?_,f.split u,f.common u,fun _ _ _ => rfl,
    fun a i j r => w a i j (f.named.mp r)⟩
  intro a
  refine ⟨g.endpoint a,g.link a,?_⟩
  intro i j e l p
  rw [long,f.vert] at p
  exact h a i j _ (f.named.mp e) (g.name i) l p.1 ((room (f.near_symm a)).mp p.2)

end Board

end
end Voronoi.Suffix
