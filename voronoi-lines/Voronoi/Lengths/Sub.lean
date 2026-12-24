import Voronoi.Lengths.Local

/-!
# Restricting the observations to a class
-/

namespace Voronoi.Lengths

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs
variable {b : Finset S.label → ℕ}
open Powers
variable {f : Frame R3} {o o' o₁ o₂ : Bool} {π : ℕ → ℕ}

variable {I : Finset (Finset S.label)} (d : I ⊆ S.M)
include d

theorem sub_hit (h : S.Hit i x y) (mi : i ∈ I) : (S.within I d).Hit i x y :=
  ⟨mi,h.left,h.right,h.ne⟩

theorem sub_routes (p : Tilted.Routes S a t) : Tilted.Routes (S.within I d) a t := by
  refine ⟨p.toMeasurements.sub d,fun _ mi => p.size3 (d mi),?_⟩
  intro i mi
  obtain ⟨x,y,h,l⟩ := p.some_short (d mi)
  exact ⟨x,y,sub_hit d h mi,l⟩

theorem sub_entry (h : Beacons.Entry S a t i x y z R f o o') (mi : i ∈ I) :
    Beacons.Entry (S.within I d) a t i x y z R f o o' := by
  have v := h.long
  obtain ⟨W,a₀,b₀⟩ := h.sign
  exact ⟨⟨⟨sub_hit d h.hit mi,h.short,h.big,h.pa,h.pt,h.eq,h.broad,h.real,h.aligned,h.thin⟩,
    sub_hit d v.hit mi,v.long,v.wide,v.upper,v.small,v.pa,v.pt,v.eq,v.tilt⟩,
    ⟨fun _ m => h.caps.direction _ (d m),fun _ m => h.caps.near _ (d m)⟩,
    ⟨W,⟨a₀.obs,a₀.wide,a₀.arm⟩,b₀⟩,h.way,h.labels,h.gap⟩

end
end Voronoi.Lengths
