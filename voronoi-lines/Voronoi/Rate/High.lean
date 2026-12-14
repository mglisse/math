import Voronoi.Rate.Motion
import Voronoi.Rate.Graphs

/-!
# Forward transfer for a tall witness and its two projected feet
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


open Context Exponent Exponent.Nearest

namespace Forward

variable {q l : ℕ} {S : Sample R3} {G : TestGraph S q} {N : R3}
variable {K H p ξ u v : ℝ}

open Height Metric

structure Input (n : ℕ) extends Sides n where
  N : R3
  H : ℝ
  K : ℝ
  c : ℝ
  δ : ℝ

abbrev Data := Σ n, Input n

def tall (a : Data) (t : ℝ) (X : R3) :=
  1 ≤ a.2.K ∧ Height.z a.2.N X = t ∧
  Tall.Mark a.2.N X a.2.A a.2.B a.2.i a.2.j
    (closedBall 0 a.2.K) (closedBall 0 a.2.K) (closedBall 0 a.2.K) a.2.K a.2.c

noncomputable def points (a : Data) (i : Fin 3) (X : R3) : R3 :=
  ![h a.2.N X,Tall.axis a.2.N X (a.2.A a.2.i),Tall.axis a.2.N X (a.2.B a.2.j)] i

noncomputable def reduced (a : Data) (i : Fin 3) (X : R3) := a.2.K⁻¹ • points a i X

theorem data_win (D : Tower W) {X : Data → W → R3} (x : (D.ctx Data).vector X) :
    D.uniform Sigma.fst (fun a w => Mixed.Win a.2.A a.2.B a.2.i a.2.j (X a w)) :=
  D.win (ι:=fun a => a.2.I) (β:=fun a => a.2.J) x
    (fun a => a.2.capL) (fun a => a.2.capR) (fun a => a.2.i) (fun a => a.2.j)
    (fun a => a.2.A) (fun a => a.2.B)

theorem tall_formula : Family Sigma.fst tall := by
  intro W _ D s Z st x
  let K := fun a : Data => a.2.K
  let A := fun a : Data => a.2.N
  let c := fun a : Data => a.2.c
  let V := D.ctx Data
  have l := x.contact A (fun _ => 0) (fun a => a.2.A a.2.i) K K c
  have r := x.contact A (fun _ => 0) (fun a => a.2.B a.2.j) K K c
  have w := x.horizontal A
  have t := ((V.fixed (fun a => 1 ≤ a.2.K)).and ((x.z A).eq st)).and
    ((w.closed_ball (fun _ => 0) K).and ((w.norm_le (V.scalar_const K)).and (l.and r)))
  refine ((D.basic _ t).and (data_win D x)).congr ?_
  exact fun _ _ => ⟨fun ⟨⟨⟨big,e⟩,b,r,l,t⟩,win⟩ => ⟨big,e,b,r,l,t,win⟩,
    fun ⟨big,e,m⟩ => ⟨⟨⟨big,e⟩,m.center,m.bound,m.left,m.right⟩,m.win⟩⟩

theorem points_formula : Outputs points := by
  intro W _ D X x i
  fin_cases i
  · exact x.horizontal (fun a => a.2.N)
  · exact (x.foot (fun a => a.2.A a.2.i)).horizontal (fun a => a.2.N)
  · exact (x.foot (fun a => a.2.B a.2.j)).horizontal (fun a => a.2.N)

theorem reduced_formula : Outputs reduced := by
  intro W _ D X x i
  exact (points_formula D x i).smul ((D.ctx Data).scalar_const (fun a => a.2.K⁻¹))

theorem reduced_cont (a : Data) (i : Fin 3) : Continuous (reduced a i) := by
  have e : Continuous (points a i) := by
    fin_cases i
    · exact (h a.2.N).continuous
    · change Continuous (fun X => Tall.axis _ X _)
      unfold Tall.axis Site.foot Site.atStation Site.station
      fun_prop
    · change Continuous (fun X => Tall.axis _ X _)
      unfold Tall.axis Site.foot Site.atStation Site.station
      fun_prop
  exact continuous_const.smul e

theorem reduced_bound (a : Data) (t : ℝ) (X : R3) (mk : tall a t X) (i : Fin 3) :
    ‖reduced a i X‖ ≤ 1 := by
  have pos := zero_lt_one.trans_le mk.1
  unfold reduced
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),
    inv_mul_le_iff₀ pos,mul_one]
  have ok : points a i X ∈ closedBall 0 a.2.K := by
    fin_cases i
    · exact mk.2.2.center
    · exact mk.2.2.left.mem
    · exact mk.2.2.right.mem
  simpa only [dist_zero_right] using mem_closedBall.mp ok

theorem tall_bounded (a : Data) (t : ℝ) : Bornology.IsBounded {X | tall a t X} := by
  refine (Metric.isBounded_iff_subset_closedBall (t • a.2.N)).mpr ⟨a.2.K,?_⟩
  intro X hx
  rw [mem_closedBall,dist_eq_norm,← hx.2.1]
  exact hx.2.2.bound

theorem tall_forward :
    ∃ k l : ℕ, ∀ (p : ℝ), 2 ≤ p → ∀ a : Data, 9/p ≤ a.2.δ →
      ∃ C : Finset ℝ, C.card ≤ (a.1+2)^l ∧ ∀ u v, 0 < u → Safe C (p^k) u (2*v) →
        Transfers (tall a) (reduced a) a.2.δ u v :=
  tall_formula.forward reduced_formula le_rfl (fun a => a.2.δ) reduced_cont tall_bounded reduced_bound

end Forward


end Voronoi.Rate
