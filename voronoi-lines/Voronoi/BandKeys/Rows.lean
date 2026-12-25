import Voronoi.BandKeys.Dyadic

/-!
# Ordered bands on incident edges
-/

namespace Voronoi.BandKeys

open Finset Exponent Exponent.Count StarTriples Compression LocalKeys
open scoped Classical
noncomputable section

variable {α β Z : Type} [LinearOrder α]
variable {E : Finset Z} {V : Bool → Z → β} {e z : Z}
variable {M : Finset (Finset α)} {s t : ℤ} {r : Finset α → ℤ}
variable {n h L J : ℕ} {a : Bool} {K : ℝ} {T : Rows α Z n}

def Ordered (r : Finset α → ℤ) (T : Rows α Z n) (V : Bool → Z → β) (E : Finset Z) :=
  ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
    ∀ i j, i < j → r (T.X i e) < r (T.X j z)

theorem ordered (p : Gaps M (key r) T V E L K) (g : 8 ≤ K) : Ordered r T V E := by
  intro a e m z u h i j lt
  have v : key r (T.X i e) ≤ 3*T.rad (key r) e i := upper (p.pos _ m i)
  have w : key r (T.C z) ≤ 2*T.rad (key r) z i := base (p.pos _ u i)
  have t := dist_triangle (key r (T.X j z)) 0 (key r (T.C z))
  rw [Real.dist_0_eq_abs,abs_of_pos (pos ..),dist_comm 0,Real.dist_0_eq_abs,abs_of_pos (pos ..)] at t
  change T.rad (key r) z j ≤ key r (T.X j z)+key r (T.C z) at t
  have b : key r (T.X i e) < key r (T.X j z) := by
    linarith only [v,w,t,p.later _ _ m _ u h _ _ lt,p.later false _ u _ u rfl _ _ lt,
      mul_le_mul_of_nonneg_right g (p.pos _ m i).le,
      mul_le_mul_of_nonneg_right g (p.pos _ u i).le,p.pos _ m i]
  exact (zpow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).lt_iff_lt.mp b

def Test (M : Finset (Finset α)) (r : Finset α → ℤ) (h L n J : ℕ) :=
  ∀ {Z β : Type} [Fintype Z] {V : Bool → Z → β} {E : Finset Z} {T : Rows α Z n},
    Size Z h → Marked M T V E L → Ordered r T V E → ThinAt V E J

theorem realizes (p : Test M r h L n J) (g : 8 ≤ K) :
    Realizes M r ℝ h L n J K :=
  ⟨key r,fun s v => p s v.toMarked (ordered v g),fun _ _ _ _ eq =>
    (zpow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective eq⟩

end
end Voronoi.BandKeys
