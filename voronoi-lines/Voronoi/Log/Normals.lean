import Voronoi.Log.Height
import Voronoi.Log.Axis
import Voronoi.Log.Away
import Voronoi.Log.Terminal

/-!
# The normal direction fixes the choice of order
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
open Nearest Budget Rate

variable {S : Sample R3} {G : TestGraph S q} {N : R3}
variable {K H p ξ C c η δ M R : ℝ} {D j l : ℕ}

theorem along_split (yes : Feasible (fun _ => ByAxis C H c))
    (no : Feasible (fun _ => OffAxis C H c)) : Feasible (fun _ => Along C H) := by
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

theorem orders (P : Angle.Family R3) (big : 201 ≤ C) :
    ∃ H₀ : ℝ, ∀ H, H₀ ≤ H → Feasible (fun _ => Along C H) := by
  let p := P.atQ 0
  obtain ⟨c,γ,M,pc,tiny,pos,cut,two⟩ := height_stage C big
  refine ⟨max (max (8*C) M) (max (2*C) (2*C/p.δ)),?_⟩
  intro H h
  obtain ⟨⟨a,b⟩,large,cap⟩ := (show (8*C ≤ H ∧ M ≤ H) ∧ (2*C ≤ H ∧ 2*C/p.δ ≤ H) by
    simpa only [max_le_iff] using h)
  have hcap := (div_le_iff₀' p.pos).mp cap
  have one := diameter_stage big a
  exact along_split (near_axis P big large hcap tiny pos cut one (two _ b))
    (away_axis P big large hcap pc tiny one)

theorem normal_stage (P : Angle.Family R3) (cap : 2*(2*(P.atQ 0).width+202) ≤ H)
    (next : Feasible (fun _ => Along (2*(P.atQ 0).width+403) H)) :
    Feasible (fun _ => SmallDiameter H) := by
  let p := P.atQ 0
  have grouped : Feasible (fun q => Normals.Ready (P.atQ q) H) := by
    have pk : 0 < 32*p.K := by linarith only [p.large]
    refine next.spatial pk P.b (Poly.const P.l) ?_
    rintro q S ⟨X,g,a,G⟩
    refine ⟨X ∘ g,?_,?_⟩
    · intro i hi
      exact Normals.early a G i hi
    · intro i hi
      exact represents (Normals.terminal a G cap i hi)
  have near : Feasible (fun q => Normals.Near (P.atQ q) H) := by
    refine grouped.group ?_
    intro q S h
    let p := P.atQ q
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
    fun _ hj => ⟨_,(mem _ (sub hj)).1,rfl⟩,close⟩

end Voronoi.Log
