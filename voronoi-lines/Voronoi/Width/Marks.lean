import Voronoi.Width.Plan

/-!
# A fixed diameter interval anywhere in space
-/

namespace Voronoi.Width

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {U₀ : (ℕ → ℕ) → Prop}

variable {α β γ ι κ : Type} {s t r d n m k b h q j a L : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3 χ} {G : TestGraph S q} {N : R3}
variable {K H p ξ C c η δ M R : ℝ} {D : ℕ}

theorem hereditary (S : Sample R3 χ) (U) (h : U ⊆ S.M) (b : normalized S) :
    normalized (S.within U h) := fun _ m => b _ (h m)

theorem at_position [Geometry χ] [Costs U₀] (V : Motion χ) (P : Angles χ)
    (v : U₀ (V.price V.need)) (z : U₀ P.labels) :
    Feasible (χ:=χ) 0 (fun _ S => normalized S ∧ Positioned S) U₀ := by
  let p := P.atQ 0
  let H := 8*radius p
  refine cutoff_cost V v (C:=H) (by unfold H; linarith only [big p]) ?_ hereditary
  refine (slim_stage P z (H:=H) le_rfl).mesh 1 (div_pos p.pos (by norm_num : (0:ℝ) < 8)) ?_
  rintro q S ⟨b,s⟩
  obtain ⟨y,mem⟩ := S.choose_role 0
  let X := fun j => (S.L (y j)).normal (S.X j) (S.r j)
  have unit (j) (hj : j ∈ S.M) : ‖X j‖ = 1 :=
    Site.unit_normal (S.positive_r _ hj) ((S.s.mark _ hj).radius _ (mem _ hj).1)
  refine ⟨X,fun i hi => (unit i hi).le,?_⟩
  intro U sub close
  exact represents ⟨hereditary S _ sub b,X,⟨s.sub sub,fun _ hj => unit _ (sub hj),
    fun _ hj => ⟨_,(mem _ (sub hj)).1,rfl⟩,
    fun i hi j hj => (close i hi j hj).trans (show p.δ/8 < p.δ/4 by linarith only [p.pos])⟩,close⟩

theorem terminals [Geometry χ] [Costs U₀] (V : Motion χ) (P : Angles χ)
    (v : U₀ (V.price V.need)) (z : U₀ P.labels) :
    Feasible (χ:=χ) 0 (fun _ S => normalized S ∧ Positions.Ready S) U₀ := by
  refine (at_position V P v z).spatial (by norm_num : (0:ℝ) < 1000) V.need v ?_
  rintro q S ⟨b,x,g,spread,G⟩
  refine ⟨x ∘ g,?_,?_⟩
  · intro i hi a
    exact Positions.early_with (V.test q) (by norm_num) spread G hi a
  · intro i _
    apply Sample.represents_inUnits _ (x (g i)) one_pos
    refine ⟨?_,Positions.at_origin spread G i⟩
    intro j hj
    change S.d j/1 ∈ _
    rw [div_one]
    exact b _ ((S.inside (f:=x ∘ g) (i:=i) (j:=j)).mp hj).1

theorem normalized_count [Geometry χ] [Costs U₀] (V : Motion χ) (P : Angles χ)
    (v : U₀ (V.price V.need)) (z : U₀ P.labels) : Feasible (χ:=χ) 0 (fun _ => normalized) U₀ := by
  refine spaced (terminals V P v z) ?_
  intro _ S b
  obtain ⟨i,p⟩ := S.choose_role 0
  let x := fun j => S.Q j (i j)
  refine ⟨x,fun j => 100*S.d j,_,one_band x (by norm_num : (0:ℝ) < 100) ?_,?_⟩
  · intro j hj
    constructor <;> linarith only [(b j hj).1,(b j hj).2]
  · intro c u _ g G
    have sub : (S.piece c u).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
    refine ⟨hereditary S _ sub b,x,g,?_,G⟩
    intro j hj y hy
    exact (S.s.mark j (sub hj)).spread _ hy _ (p j (sub hj)).1

theorem band_cost [Geometry χ] [Costs U₀] (V : Motion χ) (P : Angles χ)
    (v : U₀ (V.price V.need)) (z : U₀ P.labels) :
    Feasible (χ:=χ) 0 (fun _ S => OneBand S.M S.d) U₀ := by
  refine (normalized_count V P v z).normalize ?_
  rintro _ S ⟨D,p,b⟩
  exact S.represents_inUnits 0 p (fun _ h => normal_band p (b _ h))

theorem band_count [Geometry χ] (V : Motion χ) (P : Angles χ) :
    Feasible (χ:=χ) 0 (fun _ S => OneBand S.M S.d) :=
  band_cost V P (V.slow _) P.slow

end
end Voronoi.Width
