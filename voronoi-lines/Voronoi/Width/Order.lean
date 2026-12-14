import Voronoi.Width.Altitude
import Voronoi.Exponent.Codes

/-!
# Reversing the close observations in order of height
-/

namespace Voronoi.Width

open Finset Exponent Exponent.Count Nearest
open scoped Classical
noncomputable section

variable {χ : Option ℕ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {q k n m b l : ℕ} {S : Sample E χ} {N : E}
variable {p : Polar.Test E q χ} {H K D : ℝ} {i j : Finset S.label}
variable {X : Finset S.label → E} {g : Finset S.label → Finset S.label}

variable {x y u v : ℝ}

/-- The product of height and annulus parameter lies in a fixed range.
Separation of parameters therefore gives separation of heights. -/
theorem reverse_gap (px : 0 < x)  (gap : K*x ≤ y)
    (low : 1/8 ≤ x*u) (high : y*v ≤ 4*D) (enough : 32*D*H < K) (pd : 0 < D)
    (pv : 0 < v) : H*v < u := by
  rcases le_or_gt H 0 with e|e
  · have pu : 0 < u := pos_of_mul_pos_right (by linarith only [low] : 0 < x*u) px.le
    exact (mul_nonpos_of_nonpos_of_nonneg e pv.le).trans_lt pu
  have t := (mul_lt_mul_of_pos_right enough px).trans_le gap
  have r := (mul_lt_mul_of_pos_right t pv).trans_le high
  apply lt_of_mul_lt_mul_left _ px.le
  apply lt_of_mul_lt_mul_left _ pd.le
  linarith only [r,mul_le_mul_of_nonneg_left low pd.le]

def place (S : Sample E χ) (X : Finset S.label → E) (g : Finset S.label → Finset S.label)
    (j : Finset S.label) (i : Finset S.label) := dist (V S X g i) (V S X g j)

def observation (S : Sample E χ) (X : Finset S.label → E) (g : Finset S.label → Finset S.label)
    (j : Finset S.label) (p : Polar.Test E q χ) (w : Annuli b K) (tag : Bool) (t : Fin b)
    (x y : S.label) :=
  ∃ i, S.Hit i x y ∧ place S X g j i ∈ Set.Icc (w.lo t) (w.hi t) ∧
    decide (place S X g j i ≤ cut p * width S i) = tag

namespace Scene
variable (s : Scene p H S X g)
include s

theorem near_series (hj : j ∈ S.M) {U : Finset (Finset S.label)} (sub : U ⊆ S.M)
    (low : ∀ i ∈ U, place S X g j i ≤ cut p * width S i)
    {w : Annuli b K} {R : ℝ} (enough : 32*cut p*R < K) (pk : 0 < K)
    (f : Fin n → Fin b) (mono : StrictMono f)
    (full : ∀ t, ∃ i ∈ U, place S X g j i ∈ Set.Icc (w.lo (f t)) (w.hi (f t))) :
    ∃ B : Series (S.within U sub) (S.Z (X (g j))) n R,
      ∀ t, B.part t = U.filter (fun i =>
        place S X g j i ∈ Set.Icc (w.lo (f t.rev)) (w.hi (f t.rev))) := by
  let T (t : Fin n) := U.filter (fun i =>
    place S X g j i ∈ Set.Icc (w.lo (f t.rev)) (w.hi (f t.rev)))
  refine ⟨⟨T,fun _ => filter_subset _ _,?_,?_⟩,fun _ => rfl⟩
  · intro t
    obtain ⟨i,hi,h⟩ := full t.rev
    exact ⟨i,mem_filter.mpr ⟨hi,h⟩⟩
  · intro t v tv a ha c hc
    obtain ⟨a',la,ua⟩ := mem_filter.mp ha
    obtain ⟨c',lc,uc⟩ := mem_filter.mp hc
    have d := mono (Fin.rev_lt_rev.mpr tv)
    have pc := (w.lo_pos _).trans_le lc
    have pa := (w.lo_pos _).trans_le la
    exact reverse_gap pc ((mul_le_mul_of_nonneg_left uc pk.le).trans ((w.gaps d).trans la))
      (s.altitude (sub c') hj rfl pc (low _ c')).1
      (s.altitude (sub a') hj rfl pa (low _ a')).2 enough
      (by linarith only [pos_cut p]) ((s.on_band hj sub low).pos a')

end Scene

end
end Voronoi.Width
