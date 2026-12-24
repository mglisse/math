import Voronoi.Vane.Sign

/-!
# Angular ranges cut out by the observations themselves
-/

namespace Voronoi.Vane

open Finset Exponent Exponent.Nearest Departure Arena
open scoped Classical
noncomputable section

variable {f : Frame R3} {A B t r s δ K M α β ω θ : ℝ} {O X Y N P Q U V : R3}
variable {ι : Type} {L L' : ι → Site R3} {a b c d i j : ι}
variable {I : Finset ι} {u v w : Site R3}
variable {n m k h : ℕ} {l z : Fin n → ℝ} {e : Fin m ↪o Fin n} {p q : Fin n}

variable {g : Frame R3} {C D H L : ℝ} {a₁ a₂ : Fin n → ℝ}

variable {E : Finset ι} {d : Fin n → ι → ℝ}

def width : ℝ := (patternFormat.m:ℝ)*patternFormat.m+10^5

def rate : ℝ := 10^4*width

theorem wide : 10^5 ≤ width := le_add_of_nonneg_left (mul_self_nonneg _)
theorem large : 10^9 ≤ rate := by unfold rate; linarith only [wide]
theorem positive : 0 < rate := by linarith only [large]

structure Table (E : Finset ι) (d : Fin n → ι → ℝ) : Prop where
  pos : ∀ i, ∀ x ∈ E, 0 < d i x
  small : ∀ i, ∀ x ∈ E, d i x ≤ 1/10000
  gap : ∀ ⦃i j⦄, i < j → ∀ x ∈ E, ∀ y ∈ E, rate*d i x ≤ d j y

theorem Table.sub {V : Finset ι} (h : Table E d) (v : V ⊆ E) (t : Fin m ↪o Fin n) : Table V (d ∘ t) :=
  ⟨fun _ _ x => h.pos _ _ (v x),fun _ _ x => h.small _ _ (v x),
    fun _ _ i _ x _ y => h.gap (t.strictMono i) _ (v x) _ (v y)⟩

structure Range (E : Finset ι) (d : Fin n → ι → ℝ) (l z : Fin n → ℝ) : Prop where
  min : ∀ i, ∃ x ∈ E, d i x = 32*l i
  start : ∀ i, ∀ x ∈ E, 32*l i ≤ d i x
  stop : ∀ i, ∀ x ∈ E, 8*d i x ≤ z i
  window : Axial.Windows patternFormat l z

theorem waves (y : ∀ i, 0 < l i) (a : ∀ i, l i ≤ 1/100)
    (b : ∀ i, width*l i ≤ z i)
    (c : ∀ ⦃i j⦄, i < j → 100*z i ≤ l j) : Axial.Windows patternFormat l z := by
  refine ⟨⟨y,?_,?_,?_,c⟩,?_⟩
  · intro i
    linarith only [a i]
  · intro i
    have t := b i
    unfold width at t
    linarith only [t,y i]
  · intro i
    linarith only [mul_le_mul_of_nonneg_right wide (y i).le,b i,y i]
  intro i
  linarith only [mul_le_mul_of_nonneg_right wide (y i).le,b i,y i]

end
end Voronoi.Vane
