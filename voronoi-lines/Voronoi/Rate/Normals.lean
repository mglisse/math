import Voronoi.Rate.AwayCosts

/-!
# Combining the orders after spatial grouping by normal
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


open Exponent Exponent.Nearest Exponent.Count
open scoped Classical

variable {q l b j : ℕ} {S : Sample R3} {G : TestGraph S q} {N : R3}
variable {K H p ξ C η δ M R : ℝ} {D : ℕ → ℕ}

theorem along_split (yes : Fits (fun _ => ByAxis C H c))
    (no : Fits (fun _ => OffAxis C H c)) : Fits (fun _ => Along C H) := by
  refine yes.dichotomy no ?_
  rintro _ S ⟨sm,N,a⟩
  let f := fun i => decide (‖S.W N i‖ ≤ c*S.d i)
  refine ⟨f,?_⟩
  intro i _
  have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have eq (j) (h : j ∈ (S.piece f i).M) : f j = f i := (mem_fiber.mp h).2
  by_cases z : f i = true
  · exact .inl ⟨sm.sub sub,N,a.sub sub,fun _ hj => of_decide_eq_true ((eq _ hj).trans z)⟩
  · refine .inr ⟨sm.sub sub,N,a.sub sub,?_⟩
    intro j hj
    exact (lt_of_not_ge (fun e => z ((eq _ hj).symm.trans (decide_eq_true e)))).le

theorem diameter_stage (big : 201 ≤ C) (ht : 8*C ≤ H) : Fits (fun _ => DiameterBand C H) := by
  refine (tall_heights (K:=2*C) (by linarith only [big])).normalize ?_
  exact fun _ _ s => Tall.normalize big ht s

theorem orders (P : PolarCosts) (big : 201 ≤ C) :
    ∃ H₀ : ℝ, ∀ H, H₀ ≤ H → Fits (fun _ => Along C H) := by
  let p := P.test 0
  obtain ⟨c,γ,M,pc,tiny,pos,cut,two⟩ := height_stage C big
  refine ⟨max (max (8*C) M) (max (2*C) (2*C/p.δ)),?_⟩
  intro H h
  obtain ⟨⟨a,b⟩,large,cap⟩ := (show (8*C ≤ H ∧ M ≤ H) ∧ (2*C ≤ H ∧ 2*C/p.δ ≤ H) by
    simpa only [max_le_iff] using h)
  have hcap := (div_le_iff₀' p.pos).mp cap
  have one := diameter_stage big a
  exact along_split (near_axis P big large hcap tiny pos cut one (two _ b))
    (away_axis P big large hcap pc tiny one)

theorem normal_stage (P : PolarCosts) (cap : 2*(2*(P.test 0).width+202) ≤ H)
    (next : Fits (fun _ => Along (2*(P.test 0).width+403) H)) :
    Fits (fun _ => SmallDiameter H) := by
  let p := P.test 0
  have grouped : Fits (fun q => Normals.Ready (P.test q) H) := by
    have pk : 0 < 32*p.K := by linarith only [p.large]
    refine next.spatial pk P.steps P.codes ?_
    rintro q S ⟨X,g,a,G⟩
    refine ⟨X ∘ g,?_,?_⟩
    · intro i hi
      have A : 32*p.K = 32*(P.test q).K := by rw [P.gap q]
      rw [A]
      exact Normals.early a G i hi
    · intro i hi
      have c : 2*(2*(P.test q).width+202) ≤ H := by rw [P.width]; exact cap
      have t := Normals.terminal a G c i hi
      rw [P.width] at t
      exact represents t
  have near : Fits (fun q => Normals.Near (P.test q) H) := by
    refine grouped.group ?_
    intro q S h
    let p := P.test q
    obtain ⟨X,a⟩ := h
    refine ⟨X,fun j => p.width*(S.d j/S.r j),?_,?_⟩
    · intro i hi
      exact mul_pos (by linarith only [p.large_width])
        (div_pos (S.positive_d _ hi) (S.positive_r _ hi))
    · intro c i _ g G
      have sub : (S.piece c i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
      exact ⟨X,g,a.sub sub,G⟩
  refine near.mesh 1 (div_pos p.pos (by norm_num : (0:ℝ) < 4)) ?_
  intro q S s
  obtain ⟨y,mem⟩ := S.choose_role 0
  let X := fun j => (S.L (y j)).normal (S.X j) (S.r j)
  have unit (j) (hj : j ∈ S.M) : ‖X j‖ = 1 :=
    Site.unit_normal (S.positive_r _ hj) ((S.s.mark _ hj).radius _ (mem _ hj).1)
  refine ⟨X,fun i hi => (unit i hi).le,?_⟩
  intro U sub close
  exact represents ⟨X,s.sub sub,fun _ hj => unit _ (sub hj),
    fun _ hj => ⟨_,(mem _ (sub hj)).1,rfl⟩,by rw [P.fixed]; exact close⟩

end Voronoi.Rate
