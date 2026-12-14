import Voronoi.Exponent.ThinContacts

/-!
# The height terminal on a diameter band

Use one winning perpendicular offset to center the scaled gradients.
It need not win at any of the other marks in the band.
-/

namespace Voronoi.Exponent

open Set Finset Local Height Nearest

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {s : Scale E} {K H P : ℝ} {i j : Finset S.label} {N : E}
variable {x y : S.label} {q m : ℕ}

theorem Nearest.Sample.scaled_alt (S : Sample E χ) (p : 0 < H) (N i x) :
    z N ((S.scaled p).Q i x) = z N (S.Q i x)/H := by
  change z N (((S.L x).inUnits 0 H).foot (Site.moved 0 H (S.X i))) = _
  rw [Site.inUnits_foot,Site.moved,sub_zero,map_smul,smul_eq_mul,div_eq_inv_mul,Q]

namespace Tall

theorem High.altitude {a : Site E} {X : E} (g : High N a X H K)
    (d : Data N a P H K) (p : 0 < H) :
    |z N (a.foot X)-P| ≤ 4*K^2/H := by
  have pk := (norm_nonneg _).trans g.hor
  rw [Site.foot,Site.atStation,map_add,map_smul,smul_eq_mul,add_sub_right_comm]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  refine (add_le_add d.level (mul_le_mul g.bounds.2 g.tilt (abs_nonneg _) pk)).trans ?_
  field_simp
  linarith

namespace Band

variable (b : Band S N K) (p : 0 < H)
    (w : ∀ i ∈ S.M, S.Z N i ∈ Icc H (2*H))
include b p w

theorem pin (hi : i ∈ S.M) (hx : x ∈ i) (hj : j ∈ S.M) (hy : y ∈ j) :
    |z N (S.Q i x)-z N (S.L y).p| ≤ 4*K^2/H := by
  have g := b.lower_high hi hx p (w _ hi).1
  have a := b.lower_high hj hy p (w _ hj).1
  exact g.altitude (g.data a b.unit p ((S.s.mark _ hi).wins.win hx y)
    ((S.s.mark _ hj).wins.win hy x)) p

theorem thin (hj : j ∈ S.M) (hy : y ∈ j) (eq : s.N = N) (d : s.D = 1/H)
    (hi : i ∈ S.M) : Thin (S.scaled p) s (4*K^2) (z N (S.L y).p/H) i := by
  have large : 2 ≤ 4*K^2 := by nlinarith only [b.big]
  have k : K ≤ 4*K^2 := by nlinarith only [b.big]
  have base := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) large
  refine ⟨hi,by linarith only [large],?_,?_,?_,?_,?_,?_,?_⟩
  · rw [d,Sample.scaled_d,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (one_le_mul_of_one_le_of_one_le
      (by linarith only [large]) (b.diam i hi).1) p.le
  · rw [eq,d,Sample.scaled_W,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right ((b.center hi).trans k) p.le
  · rw [eq,Sample.scaled_Z,abs_of_pos (div_pos (b.pos hi) p)]
    exact (normal_band p (w _ hi)).2.trans large
  · intro x hx
    rw [d,Sample.scaled_Q,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right ((b.high i hi _ hx).bound.trans k) p.le
  · intro x hx
    rw [eq,d,Sample.scaled_alt,← sub_div,abs_div,abs_of_pos p]
    exact (div_le_div_of_nonneg_right (b.pin p w hi hx hj hy) p.le).trans_eq (by ring)
  · intro x hx
    rw [eq,d,Sample.scaled_u,← mul_div_assoc,mul_one]
    exact (b.lower_high hi hx p (w _ hi).1).tilt.trans
      (div_le_div_of_nonneg_right k p.le)
  · intro x hx
    rw [eq,Sample.scaled_Z,Sample.scaled_alt,← sub_div]
    refine base.trans (le_trans ?_ (le_abs_self _))
    rw [le_div_iff₀ p]
    have height : z N (S.Q i x) ≤ K :=
      (le_abs_self _).trans ((z_bound b.unit _).trans (b.high _ hi _ hx).bound)
    linarith only [height,b.tall i hi,(w i hi).1]

theorem chart : Represents (OneChart (4*(4*K^2))) S := by
  rcases S.M.eq_empty_or_nonempty with h|⟨j,hj⟩
  · refine represents ⟨⟨N,b.unit,1,one_pos,le_rfl⟩,0,fun _ hi => ?_⟩
    simp [h] at hi
  obtain ⟨y,hy,_⟩ := Sample.far hj
  have big : 1 ≤ H := by linarith only [b.big,b.tall j hj,(w j hj).2]
  let s : Scale E := ⟨N,b.unit,1/H,one_div_pos.mpr p,(div_le_one p).mpr big⟩
  refine S.represents_inUnits 0 p ⟨s,((z N (S.L y).p/H)/s.D^2) • N,?_⟩
  exact fun _ hi => (b.thin p w hj hy (s:=s) rfl rfl hi).contacts

end Band
end Tall

theorem Local.AnnularCuts.tall [ProperSpace E] (cuts : AnnularCuts E q m)
    (seed : Frame E) (big : 1 ≤ K) : Solved (Tall.Terminal K) q (E:=E) := by
  refine (cuts.one seed (show 1 ≤ 4*(4*K^2) by nlinarith only [big])).normalize ?_
  rintro S ⟨N,b,H,p,w⟩
  exact b.chart p w

/-- The remaining geometric counting stage is the terminal height band. -/
theorem Nearest.tests_of_heights [ProperSpace E] (seed : Frame E)
    (components : ∀ q : ℕ, 0 < q → ∃ N, LiftedSlice.Uniform E q N)
    (angular : ∀ q : ℕ, 0 < q → Nonempty (Angular.Decomposition E q))
    (mixed : ∀ q : ℕ, 0 < q → ∃ m D, Mixed.Cuts E q m D)
    (high : ∀ q : ℕ, 0 < q → ∃ m D, Tall.Cuts E q m D)
    (localCuts : ∀ q : ℕ, 0 < q → ∃ D, AnnularCuts E q D)
    (ht : ∀ q : ℕ, 0 < q → UniformHeight E q) : Tests E := by
  refine tests_of_bands seed components angular mixed high ?_ ?_ ht
  · intro q p H h
    obtain ⟨D,c⟩ := localCuts q p
    exact c.bounded seed h
  · intro q p K h
    obtain ⟨D,c⟩ := localCuts q p
    exact c.tall seed h

end Voronoi.Exponent
