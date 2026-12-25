import Voronoi.NamedKeys.Scale

/-!
# Reading the name in the outer part of a product
-/

namespace Voronoi.NamedKeys

open Finset Exponent Exponent.Count StarTriples Compression Towers LocalKeys
open scoped Classical
noncomputable section

variable {α β γ Z : Type} [LinearOrder α]
variable {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {M N : Finset (Finset α)} {i j : Finset α}
variable {n m b c h k L J D : ℕ} {a : Bool} {K G R t : ℝ}
variable {U Y : Type} {p q : Finset α → U} {w : Finset α → Y}
variable {T : Rows α Z n}
variable {κ : Type} {name : α → α → κ}

variable [MetricSpace U] [MetricSpace Y]

theorem Check.product (s : Check name M p h L c J K) (k : 1 ≤ K) (l : 0 < b)
    (fees : ∀ i ∈ M, Test (Overlay.fiber M p i) w h L b D K)
    (sep : ∀ i j, p i ≠ p j → R ≤ dist (p i) (p j))
    (cap : ∀ i j, dist (w i) (w j) < R) :
    Check name M (both p w) h L (b+c) (D+J) K := by
  intro Z β _ V E T size sync g
  refine ShortCore.split (fun e => ∀ i, T.rad (both p w) e (first b c i) < R) ?_ ?_
  · intro F d small
    exact ((g.sub d).pick (first b c)).inside k l size sep small fees
  intro F d large
  exact s size (sync.sub d) (((g.sub d).pick (last b c)).outside (zero_le_one.trans k) cap
    (fun e m j => g.terminal k (d m) (large e m) j))

end
end Voronoi.NamedKeys
