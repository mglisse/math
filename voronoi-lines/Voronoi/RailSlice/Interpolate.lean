import Voronoi.RailSlice.Blocks

/-!
# Following the supported points continuously between terminals
-/

namespace Voronoi.RailSlice

open Finset Exponent Exponent.Mixed CenterSlice TiltedLevel SideRails StripPaths
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {A : α → Site E} {B : β → Site E}
variable {i k : α} {j l : β} {f : Frame E}
variable {X Y P Q U N O : E} {t u s h a b c H L : ℝ} {D : Site E}

open scoped unitInterval
open LiftedSlice

def domain (A : α → Site E) (B : β → Site E) (i : α) (j : β) (f : Frame E) (O : E) :=
  {X | Win A B i j X ∧ Beam f O X ((A i).foot X) ∧ Beam (turn f) O X ((B j).foot X)}

def delta (D : Site E) (f : Frame E) (O : E) (L : ℝ) (C : ℝ → E) (t : ℝ) :=
  lift f O L (D.foot (C t))-L^2

theorem foot (D : Site E) : Continuous D.foot := by
  unfold Site.foot Site.atStation Site.station
  fun_prop

theorem delta_continuous {C : ℝ → E} (D : Site E) (f : Frame E) (O : E) (L : ℝ)
    (c : Continuous C) : Continuous (delta D f O L C) :=
  ((lift_continuous f O L).comp ((foot D).comp c)).sub continuous_const

theorem join {C : ℝ → E} {τ v : ℝ → ℝ} (pos : 0 < L)
    (c : Continuous C) (m : ∀ t ∈ Set.Icc (0:ℝ) 1, C t ∈ domain A B i j f O)
    (h : Interpolation (delta (B j) f O L C) (delta (A i) f O L C) τ v) :
    ∃ U V, U ∈ domain A B i j f O ∧ V ∈ domain A B i j f O ∧
      lift f O L ((A i).foot U) = L^2 ∧ lift f O L ((B j).foot V) = L^2 ∧
      JoinedIn (slice A B i j f O L) ((A i).foot U) ((B j).foot V) := by
  let Z (t : ℝ) := C (τ t)
  let W (t : ℝ) := mix ((A i).foot (Z t)) ((B j).foot (Z t)) (v t)
  have fz : ContinuousOn Z (Set.Icc 0 1) := c.comp_continuousOn h.time
  have g : ContinuousOn W (Set.Icc 0 1) :=
    (h.weight.smul ((foot _).comp_continuousOn fz)).add
      ((continuousOn_const.sub h.weight).smul ((foot _).comp_continuousOn fz))
  have inSet (t) (d : t ∈ Set.Icc (0:ℝ) 1) := m (τ t) (h.range t d).1
  have path : JoinedIn (slice A B i j f O L) (W 0) (W 1) := by
    refine ⟨⟨⟨_,g.restrict⟩,rfl,rfl⟩,fun t => ?_⟩
    obtain ⟨w,r,s⟩ := inSet t t.2
    have e := h.level t t.2
    unfold delta at e
    have a := (h.range t t.2).2
    exact ⟨_,TiltedLevel.level w pos r s a.1 a.2 (by linarith only [e])⟩
  have z : (0:ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have w : (1:ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  rcases h.ends with ⟨u,b⟩|⟨u,b⟩
  · refine ⟨Z 1,Z 0,inSet _ w,inSet _ z,?_,?_,?_⟩
    · simpa [delta,b,Z,sub_eq_zero] using h.level 1 w
    · simpa [delta,u,Z,sub_eq_zero] using h.level 0 z
    simpa [W,b,u,mix] using path.symm
  refine ⟨Z 0,Z 1,inSet _ z,inSet _ w,?_,?_,?_⟩
  · simpa [delta,u,Z,sub_eq_zero] using h.level 0 z
  · simpa [delta,b,Z,sub_eq_zero] using h.level 1 w
  simpa [W,b,u,mix] using path

end
end Voronoi.RailSlice
