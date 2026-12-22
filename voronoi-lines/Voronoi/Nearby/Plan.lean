import Voronoi.Nearby.Isolated
import Voronoi.Nearby.Repetition
import Voronoi.Transverse.Charts

/-!
# Two orders in one coordinate system
-/

namespace Voronoi.Nearby

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

attribute [local instance] Exposure.geometry

variable {χ : Option ℕ}
variable {α β ι κ : Type} {n m k b q : ℕ}
variable {f g : ℕ → ℕ} {S : Sample R3 χ} {G : TestGraph S q} {N : R3}
variable {K H ξ C c η δ M R : ℝ} {D : ℕ}
variable {τ ε B D₀ : ℝ} {u v X Y U V : R3} {i j : Finset S.label} {x y : S.label}
variable {A J c₁ c₂ ρ ζ γ θ : ℝ} {a s l : Finset S.label}
variable {P : Angles χ} {F : Finset (Finset S.label)}

def Turning (A : ℝ) (S : Sample R3 χ) := ∀ i ∈ S.M, Turn S i A

theorem Turning.sub (t : Turning A S) (h : F ⊆ S.M) : Turning A (S.within F h) :=
  fun _ hi => t _ (h hi)

namespace Tuning
variable (p : Tuning P A H B K c M γ ρ)
include p

/-- Test for a smaller configuration before deleting any marks. Carry
only the comparison it guarantees into the distance order. -/
theorem cluster (V : Motion χ) (leaf : Feasible (χ:=χ) 0 (fun _ => HeightBand (spanC B) H c γ)) :
    Feasible (χ:=χ) 0 (fun _ => Cluster A H γ) := by
  refine (p.tracked V leaf).dichotomy (p.isolated V) ?_
  intro _ S w
  let f := fun i => decide (NearbyMark S (4*K) ρ i)
  refine ⟨f,?_⟩
  intro i _
  have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have eq (j) (h : j ∈ (S.piece f i).M) : f j = f i := (mem_fiber.mp h).2
  by_cases z : f i = true
  · refine .inl ⟨w.sub sub,?_⟩
    intro j hj l hl ord x hx
    have a : NearbyMark S (4*K) ρ j := of_decide_eq_true ((eq _ hj).trans z)
    exact one_track (S:=S) w.toWindow p.pa (by linarith only [p.gap]) p.pos p.close
      (sub hj) a (sub hl) ord hx
  · refine .inr ⟨w.sub sub,?_⟩
    rintro j hj ⟨l,hl,e⟩
    exact z ((eq _ hj).symm.trans (decide_eq_true ⟨l,sub hl,e⟩))

theorem window (V : Motion χ) (leaf : Feasible (χ:=χ) 0 (fun _ => HeightBand (spanC B) H c γ)) :
    Feasible (χ:=χ) 0 (fun _ => Window A H) := by
  have wide := (large_foot_test V p.pg (by linarith only [p.short,p.low])).count
    ((Width.band_count V P).mono fun _ _ h => h.2)
    (fun _ w _ h => ⟨w.1.sub h,fun _ hi => w.2 _ (h hi)⟩)
  refine (p.cluster V leaf).dichotomy wide ?_
  intro _ S w
  let f := fun i => decide (∃ x ∈ i, ‖S.Q i x‖ ≤ γ*S.d i)
  refine ⟨f,?_⟩
  intro i _
  have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have eq (j) (h : j ∈ (S.piece f i).M) : f j = f i := (mem_fiber.mp h).2
  by_cases z : f i = true
  · exact .inl ⟨w.sub sub,fun _ hj => of_decide_eq_true ((eq _ hj).trans z)⟩
  · refine .inr ⟨w.sm.1.sub sub,?_⟩
    intro j hj x hx
    exact (lt_of_not_ge (fun e => z ((eq _ hj).symm.trans (decide_eq_true ⟨x,hx,e⟩)))).le

end Tuning

theorem positioned (V : Motion χ) (P : Angles χ) (pa : 0 < A) :
    Feasible (χ:=χ) 0 (fun _ S => Turning A S ∧ Positioned S) := by
  obtain ⟨H,B,K,c,M,γ,ρ,p,leaf⟩ := tune V P pa
  have big : 201 ≤ H := by linarith only [p.high,p.big]
  refine cutoff_with V (C:=H) (by linarith only [big]) ?_ (fun _ _ h t => t.sub h)
  refine (p.window V leaf).mesh 1 one_pos ?_
  rintro _ S ⟨t,sm⟩
  have h (i) (hi : i ∈ S.M) := distant sm.1 hi big (sm.2 i hi)
  refine ⟨view S,fun _ hi => (h _ hi).unit.le,?_⟩
  intro U sub cap
  exact represents ⟨sm.sub sub,fun _ hi =>
    ⟨hi,(h _ (sub hi)).length,(h _ (sub hi)).size⟩,t.sub sub,fun _ hi _ hj =>
      (cap _ hi _ hj).le⟩

end
end Voronoi.Nearby
