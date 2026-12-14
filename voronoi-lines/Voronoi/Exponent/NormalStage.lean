import Voronoi.Exponent.Polar

/-!
# The spatial tree of normals, §6.3

The multiplier M and the constant C in (26) are fixed by the
angular test. The lower bound H on r/d can then be made arbitrarily
large. It does not enter the choice of C.
-/

namespace Voronoi.Exponent.Nearest

open Finset Count Height
open scoped Classical

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {q : ℕ} {S : Sample E χ} {C H : ℝ} {N : E}

structure Axis (S : Sample E χ) (N : E) (C : ℝ) : Prop where
  unit : ‖N‖ = 1
  data : ∀ i ∈ S.M, ∀ x ∈ i,
    Localized N (S.X i) (S.L x) (S.d i) (S.r i) C

def Along (C H : ℝ) (S : Sample E χ) : Prop :=
  SmallDiameter H S ∧ ∃ N, Axis S N C

theorem Axis.sub {U : Finset (Finset S.label)} (a : Axis S N C) (h : U ⊆ S.M) :
    Axis (S.within U h) N C := ⟨a.unit,fun _ hi => a.data _ (h hi)⟩

theorem Along.sub {U : Finset (Finset S.label)} (a : Along C H S) (h : U ⊆ S.M) :
    Along C H (S.within U h) :=
  ⟨a.1.sub h,by obtain ⟨N,t⟩ := a.2; exact ⟨N,t.sub h⟩⟩

namespace Normals

variable {p : Polar.Test E q χ}

structure Chart (p : Polar.Test E q χ) (H : ℝ) (S : Sample E χ)
    (X : Finset S.label → E) : Prop where
  data : SmallDiameter H S
  unit : ∀ i ∈ S.M, ‖X i‖ = 1
  head : ∀ i ∈ S.M, ∃ y ∈ i, X i = (S.L y).normal (S.X i) (S.r i)
  cap : ∀ i ∈ S.M, ∀ j ∈ S.M, ‖X i-X j‖ < p.δ/4

def Near (p : Polar.Test E q χ) (H : ℝ) (S : Sample E χ) : Prop :=
  ∃ X, Chart p H S X

def Ready (p : Polar.Test E q χ) (H : ℝ) (S : Sample E χ) : Prop :=
  ∃ X g, Chart p H S X ∧
    Grouping.Class S.M X (fun i => p.width*(S.d i/S.r i)) g

variable {X : Finset S.label → E} {g : Finset S.label → Finset S.label}

theorem Chart.sub {U : Finset (Finset S.label)} (a : Chart p H S X)
    (h : U ⊆ S.M) : Chart p H (S.within U h) X :=
  ⟨a.data.sub h,fun _ hi => a.unit _ (h hi),fun _ hi => a.head _ (h hi),
    fun _ hi _ hj => a.cap _ (h hi) _ (h hj)⟩

theorem terminal (a : Chart p H S X)
    (G : Grouping.Class S.M X (fun i => p.width*(S.d i/S.r i)) g)
    (cap : 2*(2*p.width+202) ≤ H) (i) (hi : i ∈ S.M) :
    Along (2*p.width+403) H (S.piece (X ∘ g) i) := by
  let U := (S.piece (X ∘ g) i).M
  have sub : U ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have unit := a.unit _ (G.mem i hi)
  refine ⟨a.data.sub sub,_,unit,?_⟩
  intro j hj y hy
  have m := sub hj
  have e : X (g j) = X (g i) := (S.inside (f:=X ∘ g) (i:=i) (j:=j)).mp hj |>.2
  obtain ⟨z,hz,head⟩ := a.head j m
  have w := S.s.mark j m
  have o := G.normal_inner m rfl w.positive head (w.spread _ hy _ hz)
  rw [e] at o
  have enough : (2*p.width+202)*S.d j ≤ S.r j/2 := by
    linarith only [a.data.2 j m,mul_le_mul_of_nonneg_right cap (S.positive_d j m).le]
  exact Grouping.localized unit w.positive (a.data.1 _ m _ hy) o enough
    (le_trans (by norm_num) p.large_width)

theorem angle (a : Chart p H S X)
    (G : Grouping.Class S.M X (fun i => p.width*(S.d i/S.r i)) g)
    {i j : Finset S.label} (hi : i ∈ S.M) (hj : j ∈ S.M)
    (pos : 0 < dist (X (g j)) (X (g i))) (y) (hy : y ∈ j) :
    Grouping.Angle (X (g i)) (S.X j) (S.L y) (dist (X (g j)) (X (g i))) (S.r j) p.δ := by
  have ne : g j ≠ g i := fun e => pos.ne' (by rw [e,dist_self])
  obtain ⟨z,hz,head⟩ := a.head j hj
  have w := S.s.mark j hj
  have s := a.cap _ (G.mem _ hj) _ (G.mem _ hi)
  rw [← dist_eq_norm] at s
  exact Grouping.angle_of_width (a.unit _ (G.mem i hi)) w.positive pos
    (by linarith only [s,p.small]) p.pos p.small (w.radius _ hy)
    (G.normal_outer hj hi rfl ne rfl rfl p.large_width w.positive head (w.spread y hy z hz))
    p.enough (a.data.1 _ hj _ hy)

theorem early_at {b : ℕ} (bound : p.Controls S b) (a : Chart p H S X)
    (G : Grouping.Class S.M X (fun i => p.width*(S.d i/S.r i)) g)
    (i) (hi : i ∈ S.M) (w : Annuli p.b (32*p.K)) :
    Sparse univ (w.record (occurrences S.M) (X ∘ g) i) q b := by
  let N := X (g i)
  have cut := bound N (a.unit _ (G.mem i hi)) (fun t => w.lo t/8)
    (fun t => 4*w.hi t) (fun t => by linarith only [w.lo_pos t])
    (fun t => by linarith only [w.lo_pos t,w.valid t])
    (fun t u lt => by linarith only [w.gaps lt])
  refine cut.mono ?_
  intro x y h t
  obtain ⟨j,hj,b,c⟩ := h.2 t
  have m := Sample.hit (S:=S) hj
  have d := (w.lo_pos t).trans_le b
  have e := angle a G hi m.mem d x m.left
  have s := a.cap _ (G.mem _ m.mem) _ (G.mem _ hi)
  rw [← dist_eq_norm] at s
  have l : w.lo t/8 ≤ Polar.β S N j :=
    (div_le_div_of_nonneg_right b (by norm_num : (0:ℝ) ≤ 8)).trans e.lower
  refine ⟨j,⟨m,?_,(by linarith only [w.lo_pos t,l]),?_,?_⟩,l,?_⟩
  · exact lt_of_lt_of_le (half_pos (S.positive_r _ m.mem)) e.low
  · exact e.upper.trans (by linarith only [s])
  · exact fun z hz => (angle a G hi m.mem d z (m.mem_of hz)).small
  · exact e.upper.trans (mul_le_mul_of_nonneg_left c (by norm_num))

theorem early (a : Chart p H S X)
    (G : Grouping.Class S.M X (fun i => p.width*(S.d i/S.r i)) g)
    (i) (hi : i ∈ S.M) (w : Annuli p.b (32*p.K)) :
    Sparse univ (w.record (occurrences S.M) (X ∘ g) i) q (p.l*Budget.levels S.n) :=
  early_at (p.cover S) a G i hi w

theorem solve [ProperSpace E] (p : Polar.Test E q) (cap : 2*(2*p.width+202) ≤ H)
    (next : Solved (Along (2*p.width+403) H) q (E:=E)) :
    Solved (SmallDiameter H) q (E:=E) := by
  have grouped : Solved (Ready p H) q := by
    have pk : 0 < 32*p.K := by linarith only [p.large]
    refine next.spatial (F:=E) pk p.b p.l ?_
    intro S h
    obtain ⟨X,g,a,G⟩ := h
    exact ⟨X ∘ g,early a G,fun i hi => represents (terminal a G cap i hi)⟩
  have near : Solved (Near p H) q := by
    refine Solved.group_with (F:=E) ?_ grouped
    intro S h
    obtain ⟨X,a⟩ := h
    refine ⟨X,fun j => p.width*(S.d j/S.r j),?_,?_⟩
    · intro i hi
      exact mul_pos (by linarith only [p.large_width])
        (div_pos (S.positive_d _ hi) (S.positive_r _ hi))
    · intro c i _ g G
      have sub : (S.piece c i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
      exact ⟨X,g,a.sub sub,G⟩
  refine near.mesh 1 (div_pos p.pos (by norm_num : (0:ℝ) < 4)) ?_
  intro S s
  obtain ⟨y,mem⟩ := S.choose_role 0
  let X := fun j => (S.L (y j)).normal (S.X j) (S.r j)
  have unit (j) (hj : j ∈ S.M) : ‖X j‖ = 1 :=
    Site.unit_normal (S.positive_r _ hj) ((S.s.mark _ hj).radius _ (mem _ hj).1)
  refine ⟨X,fun i hi => (unit i hi).le,?_⟩
  intro U sub close
  exact represents ⟨X,s.sub sub,fun _ hj => unit _ (sub hj),
    fun _ hj => ⟨_,(mem _ (sub hj)).1,rfl⟩,close⟩

end Normals

/-- The order of constants in Section 11 up through (26). -/
theorem tests_of_localized [ProperSpace E] (f : Frame E)
    (components : ∀ q : ℕ, 0 < q → ∃ N, LiftedSlice.Uniform E q N)
    (angular : ∀ q : ℕ, 0 < q → Nonempty (Polar.Test E q))
    (bounded : ∀ q : ℕ, 0 < q → ∀ H : ℝ, 1 ≤ H → Solved (BoundedBand H) q (E:=E))
    (next : ∀ q : ℕ, 0 < q → ∀ C : ℝ, 201 ≤ C →
      ∃ H₀ : ℝ, ∀ H, H₀ ≤ H → Solved (Along C H) q (E:=E)) : Tests E := by
  refine tests_of_positioned f components ?_
  intro q pos
  obtain ⟨N,c⟩ := components q pos
  obtain ⟨p⟩ := angular q pos
  obtain ⟨H₀,s⟩ := next q pos (2*p.width+403) (by linarith only [p.large_width])
  let H := max H₀ (2*(2*p.width+202))
  have cap : 2*(2*p.width+202) ≤ H := le_max_right _ _
  exact cutoff_stage f c (bounded q pos H (by linarith only [cap,p.large_width]))
    (Normals.solve p cap (s H (le_max_left _ _)))

end Voronoi.Exponent.Nearest
