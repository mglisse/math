import Voronoi.Needle.Choose

/-!
# Both other chords inherit width and reach
-/

namespace Voronoi.Needle

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Powers Tickets
variable {R₀ : Trio (Finset S.label) S.label}

theorem smaller (pk : 4 ≤ K) (m : i ∈ S.M) (fail : ¬Soft.Large S K i) :
    ¬ Soft.Large S 4 i := by
  intro t
  apply fail
  intro x r y l b
  have v := S.positive_d _ m
  have w : 0 ≤ Soft.span S i x y := le_max_of_le_left (norm_nonneg _)
  have f : 0 < length S i x y := length_pos ⟨m,r,l,b⟩
  have g : 0 ≤ Soft.gap S x y := Bundle.gap_nonneg _ _
  rcases t x r y l b with h|⟨h,z⟩|h
  · exact .inl (h.trans (mul_le_mul_of_nonneg_right pk f.le))
  · have u := mul_le_mul_of_nonneg_right pk w
    exact .inr (.inl ⟨h.trans (mul_le_mul_of_nonneg_right u v.le),z.trans u⟩)
  exact .inr (.inr (h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right pk g) v.le)))

namespace Roles

variable (b : Roles S a n K R₀)
include b

theorem sub (j : I ⊆ S.M) : Roles (S.within I j) a n K R₀ :=
  ⟨b.valid.sub j,fun _ m => b.triple _ (j m),fun _ m => (b.short _ (j m)).sub j m⟩

theorem three (m : i ∈ S.M) : i.card = 3 :=
  (congrArg card (b.triple _ m).symm).trans (b.valid.2 _ m)

theorem hit (m : i ∈ S.M) (r : Option Bool) : S.Hit i (R₀.pair r i).1 (R₀.pair r i).2 := by
  have z := b.valid.pair m r
  rw [b.triple _ m] at z
  exact ⟨m,z.1,z.2.1,z.2.2⟩

theorem long (m : i ∈ S.M) (e : Bool) : S.Hit i (R₀.atEnd e i) (R₀.z i) :=
  b.hit m (some e)

/-- Neither long chord can be another short chord. -/
theorem reach (m : i ∈ S.M) (e : Bool) :
    S.d i ≤ 2*length S i (R₀.atEnd e i) (R₀.z i) := by
  by_contra! h
  have z := b.short _ m
  have y := b.valid.distinct m
  rcases Powers.unique (b.three m) z.hit (b.long m e) z.short h with q|q
  · exact y.2.2 q.2.symm
  exact y.2.1 q.2.symm

theorem thick (u : Hard n K S) (pk : 4 ≤ K) (p : Measurements S a t)
    (m : i ∈ S.M) (e : Bool) :
    a i*S.d i ≤ 18*width S i (R₀.atEnd e i) (R₀.z i) := by
  rw [← Tilted.measured p m]
  exact protect m (b.three m) (smaller pk m (u.2 _ m).2.2) (b.long m e) (b.reach m e)

theorem both (m : i ∈ S.M) (e : Bool) :
    S.Hit i (R₀.atEnd e i) (R₀.atEnd (!e) i) := by
  cases e
  · exact (b.short _ m).hit
  exact (b.short _ m).hit.symm

end Roles

end
end Voronoi.Needle
