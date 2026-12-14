import Voronoi.Exponent.LocalAcute

/-!
# Orienting the comparisons on a whole run by a single coordinate

The slope at a common reference point determines the sign of the
approximation at each scale. This gives a total order even when sites
in the test have arbitrarily small separation.
-/

namespace Voronoi.Exponent.Local

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : Scale E} {f : Frame E} {O T U : E} {i j : Site E} {G : Quad E}
variable {θ ε ε₁ t l K η ξ : ℝ} {I : Set ℝ}

noncomputable def slope (s : Scale E) (f : Frame E) (O T : E) (θ : ℝ) (i : Site E) :=
  inner ℝ (s.Q i (O + θ • T)) f.e

def Estimate (s : Scale E) (f : Frame E) (O T : E) (i j : Site E)
    (K η ε ε₁ : ℝ) (I : Set ℝ) : Prop :=
  ∃ u : ℝ, ∀ t ∈ I, ∃ l : ℝ, 0 < l*u ∧
    |s.f i (O+t • T) - s.f j (O+t • T)| ≤ ε₁*t*|l| ∧
    ∀ Z, Tube f.N T K η Z →
      ‖s.Q i (O+t • Z) - s.Q j (O+t • Z) - l • f.e‖ ≤ ε*|l|

theorem Controlled.estimate (h : Controlled G f T K η ε ε₁ I)
    (value : ∀ z, G.value z = s.f i (O+z) - s.f j (O+z))
    (grad : ∀ z, G.grad z = s.Q i (O+z) - s.Q j (O+z)) :
    Estimate s f O T i j K η ε ε₁ I := by
  simpa only [Controlled,Estimate,value,grad] using h

theorem Estimate.weaken {δ δ₁ : ℝ} (h : Estimate s f O T i j K η ε ε₁ I)
    (pt : ∀ t ∈ I, 0 < t) (he : ε ≤ δ) (hg : ε₁ ≤ δ₁) :
    Estimate s f O T i j K η δ δ₁ I := by
  obtain ⟨u,h⟩ := h
  refine ⟨u,fun t ht => ?_⟩
  obtain ⟨l,pl,v,d⟩ := h t ht
  exact ⟨l,pl,v.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hg (pt _ ht).le) (abs_nonneg _)),
    fun z hz => (d z hz).trans (mul_le_mul_of_nonneg_right he (abs_nonneg _))⟩

theorem tube_center (f : Frame E) (T : E) (pk : 0 ≤ K) (ne : 0 ≤ η) :
    Tube f.N T K η T := ⟨0,0,by simpa,by simpa,by simp⟩

theorem slope_sign {u : ℝ} (close : ‖U - l • f.e‖ ≤ ε*|l|)
    (small : ε ≤ 1/8) (signed : 0 < l*u) :
    (0 < inner ℝ U f.e ∧ 0 < u) ∨ (inner ℝ U f.e < 0 ∧ u < 0) := by
  rcases (mul_pos_iff.mp signed) with ⟨pl,pu⟩|⟨nl,nu⟩
  · rw [abs_of_pos pl] at close
    exact Or.inl ⟨cone_order close small pl,pu⟩
  · rw [abs_of_neg nl] at close
    have e : ‖-U - (-l) • f.e‖ ≤ ε*(-l) := by
      rwa [neg_smul,neg_sub_neg,norm_sub_rev]
    have a := cone_order e small (neg_pos.mpr nl)
    rw [inner_neg_left,neg_pos] at a
    exact Or.inr ⟨a,nu⟩

theorem Estimate.different (h : Estimate s f O T i j K η ε ε₁ I) (hθ : θ ∈ I)
    (pk : 0 ≤ K) (ne : 0 ≤ η) (small : ε ≤ 1/8) :
    slope s f O T θ i ≠ slope s f O T θ j := by
  obtain ⟨u,h⟩ := h
  obtain ⟨l,hlu,_,cone⟩ := h _ hθ
  have sign := slope_sign (cone T (tube_center _ _ pk ne)) small hlu
  rw [inner_sub_left] at sign
  exact sub_ne_zero.mp (sign.elim (fun h => h.1.ne') (fun h => h.1.ne))

theorem Estimate.orient (h : Estimate s f O T i j K η ε ε₁ I)
    (hθ : θ ∈ I) (pk : 0 ≤ K) (ne : 0 ≤ η) (small : ε ≤ 1/8)
    (order : slope s f O T θ j < slope s f O T θ i) (ht : t ∈ I) :
    ∃ l : ℝ, 0 < l ∧
      |s.f i (O+t • T) - s.f j (O+t • T)| ≤ ε₁*t*l ∧
      ∀ Z, Tube f.N T K η Z →
        ‖s.Q i (O+t • Z) - s.Q j (O+t • Z) - l • f.e‖ ≤ ε*l := by
  obtain ⟨u,h⟩ := h
  obtain ⟨m,hmu,_,cone⟩ := h _ hθ
  have sign := slope_sign (cone T (tube_center _ _ pk ne)) small hmu
  rw [inner_sub_left] at sign
  have pu : 0 < u := (sign.resolve_right fun z => (sub_pos.mpr order).asymm z.1).2
  obtain ⟨l,hlu,val,g⟩ := h _ ht
  have pl := pos_of_mul_pos_left hlu pu.le
  rw [abs_of_pos pl] at val g
  exact ⟨l,pl,val,g⟩

theorem Estimate.positive (h : Estimate s f O T i j K η ε ε₁ I)
    (pt : 0 < θ) (big : 1 ≤ K) (pη : 0 < η) (tiny : η ≤ 1)
    (small : ε ≤ 1/8) (center : ε₁ ≤ η/32)
    (sub : Icc (θ-θ/2) (θ+θ/2) ⊆ I)
    (order : slope s f O T θ j < slope s f O T θ i) :
    Positive s f O T i j θ (θ/2) (η*θ/4) ε := by
  intro t ht
  have hθ : θ ∈ I := sub ⟨by linarith,by linarith⟩
  have pk := zero_le_one.trans big
  obtain ⟨l,pl,val,cone⟩ := h.orient hθ pk pη.le small order (sub ht)
  have low : θ/2 ≤ t := by linarith only [ht.1]
  have high : t ≤ 2*θ := by linarith only [ht.2,pt]
  have pos := (half_pos pt).trans_le low
  refine ⟨l,pl,val.trans ?_,?_⟩
  · have c := mul_le_mul center high pos.le (by positivity)
    linarith only [mul_le_mul_of_nonneg_right c pl.le]
  · intro y hy x hx
    have le : η*θ/4 ≤ η*t := by
      linarith only [mul_le_mul_of_nonneg_left low pη.le,mul_pos pη pt]
    obtain ⟨Z,tube,eq⟩ := to_tube f T pos
      ((abs_le.mpr hy).trans (le.trans (mul_le_mul_of_nonneg_right (tiny.trans big) pos.le)))
      ((abs_le.mpr hx).trans le)
    dsimp only
    rw [eq]
    exact cone Z tube

end Voronoi.Exponent.Local
