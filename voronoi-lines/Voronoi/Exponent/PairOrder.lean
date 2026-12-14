import Voronoi.Exponent.HeightNormal

/-!
# Comparing only two sets of wins at a time

For a fixed height-band test the chart, order of slopes and origin
may vary with the two labels. The scalar order of the edge witnesses
is common to the entire graph. A pair with very different sizes uses
only the one-sided secant condition.
-/

namespace Voronoi.Exponent.Height

open Local Comparisons

variable {ι α : Type*} {V : Finset ι} {t : ι → ℝ} {a : ι → α} {i j : α}

def Before (V : Finset ι) (t : ι → ℝ) (a : ι → α) (i j : α) : Prop :=
  ∀ x ∈ V, a x = i → ∀ y ∈ V, a y = j → t x < t y

def Split (V : Finset ι) (t : ι → ℝ) (a : ι → α) (i j : α) : Prop :=
  Before V t a i j ∨ Before V t a j i

theorem consecutive (pairs : ∀ i j, i ≠ j → Split V t a i j) :
    Consecutive V t a := by
  intro x hx y hy z hz xy yz same
  by_contra diff
  rcases pairs _ _ diff with ij|ji
  · exact yz.not_gt (ij _ hz same.symm _ hy rfl)
  · exact xy.not_gt (ji _ hy rfl _ hx rfl)

theorem split_of_signed {m : ℝ} (pos : ∀ x ∈ V, a x = i → ∀ y ∈ V, a y = j →
    0 < (t y-t x)*m) : Split V t a i j := by
  rcases le_total 0 m with p|n
  · exact Or.inl fun x hx ax y hy ay =>
      sub_pos.mp (pos_of_mul_pos_left (pos x hx ax y hy ay) p)
  · refine Or.inr fun y hy ay x hx ax => ?_
    by_contra! h
    exact (pos x hx ax y hy ay).not_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) n)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : Scale E} {f : Frame E} {O T R L U e : E} {K η ε ε₁ r v : ℝ}
variable {I : Set ℝ} {S : α → Site E} {P : ι → E}

/-- Widely separated sizes. No score-gradient hypothesis is needed. -/
theorem wide (different : L ≠ R) (small : 8*(r+v) ≤ ‖L-R‖)
    (trans : ‖L-R‖/2 ≤ |inner ℝ f.e (L-R)|)
    (tests : ∀ x ∈ V, a x = i → ∀ y ∈ V, a y = j →
      t x ≠ t y ∧ ∃ dy, Bounds ((t y-t x) • f.e) L R dy r v) :
    Split V t a i j := by
  apply split_of_signed (m:=inner ℝ f.e (L-R))
  intro x hx ax y hy ay
  obtain ⟨ne,dy,b⟩ := tests x hx ax y hy ay
  exact b.fixed_order different small trans (sub_ne_zero.mpr ne.symm)

/-- Either small labels or comparable large labels. -/
theorem local_pair (ne : i ≠ j)
    (wins : UniqueWins V a (fun k x => (S k).score (P x)))
    (est : Estimate s f O T (S i) (S j) K η ε ε₁ I)
    (tube : ∀ x ∈ V, a x = i ∨ a x = j → InTube f O T K η I (s.chart (P x)))
    (trans : ∀ x ∈ V, a x = i ∨ a x = j → ∀ y ∈ V, a y = i ∨ a y = j → t x ≤ t y →
      ε*‖s.chart (P y-P x)‖ ≤ inner ℝ f.e (s.chart (P y-P x))) :
    Split V t a i j := by
  classical
  let W := V.filter (fun x => a x = i ∨ a x = j)
  have w (x : ι) : x ∈ W ↔ x ∈ V ∧ (a x = i ∨ a x = j) := by simp [W]
  have loc (x : ι) (hx : x ∈ W) := tube x ((w x).mp hx).1 ((w x).mp hx).2
  have axis (x : ι) (hx : x ∈ W) (y : ι) (hy : y ∈ W) (le : t x ≤ t y) :=
    trans x ((w x).mp hx).1 ((w x).mp hx).2 y ((w y).mp hy).1 ((w y).mp hy).2 le
  have order := est.one_way (P:=fun x => s.chart (P x)) (V:=W) (t:=t) loc
    (by intro x hx y hy le; simpa only [map_sub] using axis x hx y hy le)
  have pref (x : ι) (hx : x ∈ V) (ax : a x = i) (y : ι) (hy : y ∈ V) (ay : a y = j) :
      s.f (S i) (s.chart (P y)) - s.f (S j) (s.chart (P y)) <
      s.f (S i) (s.chart (P x)) - s.f (S j) (s.chart (P x)) := by
    have l := wins x hx j (ax ▸ ne)
    have r := wins y hy i (ay ▸ ne.symm)
    rw [ax] at l
    rw [ay] at r
    have p := pow_pos s.pos 2
    simpa only [Scale.f,s.physical_chart] using
      lt_trans (sub_neg.mpr ((div_lt_div_iff_of_pos_right p).mpr r))
        (sub_pos.mpr ((div_lt_div_iff_of_pos_right p).mpr l))
  rcases order with up|down
  · refine Or.inr fun y hy ay x hx ax => lt_of_not_ge fun le => ?_
    exact (pref x hx ax y hy ay).not_ge
      (up _ ((w x).mpr ⟨hx,Or.inl ax⟩) _ ((w y).mpr ⟨hy,Or.inr ay⟩) le)
  · refine Or.inl fun x hx ax y hy ay => lt_of_not_ge fun le => ?_
    exact (pref x hx ax y hy ay).not_ge
      (down _ ((w y).mpr ⟨hy,Or.inr ay⟩) _ ((w x).mpr ⟨hx,Or.inl ax⟩) le)

end Voronoi.Exponent.Height
