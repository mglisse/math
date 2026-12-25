import Voronoi.NamedKeys.Product

/-!
# Composing with ordinary inner tests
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

variable [Finite α] [NormedAddCommGroup U] [NormedSpace ℝ U] [MetricSpace Y]

theorem Check.compose (s : Check name M p h L c J K) (k : 1 ≤ K) (l : 0 < b)
    (fees : ∀ i ∈ M, Test (Overlay.fiber M p i) w h L b D K) :
    ∃ z : Finset α → U × Y, Check name M z h L (b+c) (D+J) K ∧
      ∀ i j, z i = z j → p i = p j ∧ w i = w j := by
  obtain ⟨R,_,cap⟩ := Overlay.radius w
  obtain ⟨q,d,y,sep⟩ := NamedKeys.prepare s (zero_le_one.trans k) R
  have inside (i) (m : i ∈ M) : Test (Overlay.fiber M q i) w h L b D K :=
    Test.sub (fees i m) fun j l => mem_filter.mpr ⟨(mem_filter.mp l).1,(y j i).mp (mem_filter.mp l).2⟩
  exact ⟨_,d.product k l inside sep cap,fun _ _ g =>
    ⟨(y _ _).mp (congrArg Prod.fst g),congrArg Prod.snd g⟩⟩

end
end Voronoi.NamedKeys
