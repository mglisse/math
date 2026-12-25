import Voronoi.StationBands.Intervals

/-!
# Comparisons of chord lengths along walks of four edges
-/

namespace Voronoi.StationBands

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps Stations StationStars
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {f : Frame R3} {s : ℝ} {w : Finset S.label → ℝ}
variable {T₈ : Table S Z 8} {R₀ : Fin 8 → Set ℝ}
variable {s₁ : Bool} {x₀ y₀ : S.label}

/-- The selected second contacts are far from every nearby anchor.
Bounds relative to the observation on the final edge suffice. -/
structure Long (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z)
    (Y : Z → R3) : Prop where
  pin : ∀ ⦃e z⦄, Walk V E e 4 z → ∀ i j,
    1000*dist (contact T i e false) (Y z) < len T j z
  core : ∀ ⦃e z⦄, Walk V E e 4 z → ∀ j, 1000*dist (T.Q e true) (Y z) < len T j z
  jump : ∀ ⦃e z⦄, Walk V E e 4 z → ∀ i j, i < j → 100*len T i e < len T j z

theorem Long.pick (p : Long T V E Y) (u : F ⊆ E) (t : Fin b ↪o Fin n) :
    Long (T.pick t) V F Y :=
  ⟨fun _ _ h i j => p.pin (h.sub u) (t i) (t j),
    fun _ _ h j => p.core (h.sub u) (t j),
    fun _ _ h _ _ l => p.jump (h.sub u) _ _ (t.strictMono l)⟩

/-- Choose the anchor on a shortest chord, while keeping the
angular measurements unchanged. -/
theorem Long.origin (p : Long T₈ V E Y) (q : Seen T₈ V E L)
    (u : F ⊆ E) (v : F.Nonempty) (h : ∀ e ∈ F, ∀ z ∈ F, Walk V E e 4 z) :
    ∃ O s, ∀ e ∈ F, ∀ i, Close T₈ O s i e := by
  let W := F ×ˢ (univ : Finset (Fin 8))
  have ne : W.Nonempty := v.product univ_nonempty
  let D (x : Z × Fin 8) := len T₈ x.2 x.1
  obtain ⟨⟨z,j⟩,m,l⟩ := W.exists_min_image D ne
  have n : z ∈ F := (mem_product.mp m).1
  let Q (x : Z × Fin 8) := max (dist (contact T₈ x.2 x.1 false) (Y z)) (dist (T₈.Q x.1 true) (Y z))
  obtain ⟨⟨y,k⟩,b,r⟩ := W.exists_max_image Q ne
  have t : Walk V E y 4 z := h y (mem_product.mp b).1 _ n
  have a : 1000*Q (y,k) < len T₈ j z := by
    unfold Q
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1000)]
    exact max_lt (p.pin t k j) (p.core t j)
  refine ⟨Y z,Q (y,k),?_⟩
  intro e m i
  have w : (e,i) ∈ W := mem_product.mpr ⟨m,mem_univ i⟩
  exact ⟨q.outer _ (u m) i,(le_max_left _ (dist (T₈.Q e true) (Y z))).trans (r (e,i) w),
    (le_max_right (dist (contact T₈ i e false) (Y z)) _).trans (r (e,i) w),a.trans_le (l (e,i) w)⟩

end
end Voronoi.StationBands
