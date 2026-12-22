import Voronoi.Nearby.Compare

/-!
# What a smaller mark at comparable center distance implies
-/

namespace Voronoi.Nearby

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α β ι κ : Type} {n m k b q : ℕ}
variable {f g : ℕ → ℕ} {S : Sample R3 χ} {G : TestGraph S q} {N : R3}
variable {K H ξ C c η δ M R : ℝ} {D : ℕ}
variable {τ ε B D₀ : ℝ} {u v X Y U V : R3} {i j : Finset S.label} {x y : S.label}
variable {A J c₁ c₂ ρ ζ γ θ : ℝ} {a s l : Finset S.label}

variable {F : Finset (Finset S.label)}

/-- Geometric information common to a part of the marks. -/
structure Window (A H : ℝ) (S : Sample R3 χ) : Prop where
  sm : SmallDiameter H S
  good : ∀ i ∈ S.M, Pose S i
  turn : ∀ i ∈ S.M, Turn S i A
  cap : ∀ i ∈ S.M, ∀ j ∈ S.M, ‖view S i-view S j‖ ≤ 1

theorem Window.sub (h : Window A H S) (f : F ⊆ S.M) : Window A H (S.within F f) :=
  ⟨h.sm.sub f,fun _ hi => ⟨hi,(h.good _ (f hi)).length,(h.good _ (f hi)).size⟩,
    fun _ hi => h.turn _ (f hi),fun _ hi _ hj => h.cap _ (f hi) _ (f hj)⟩

/-- A much smaller contact configuration at comparable distance
and in a narrow cone about this center. -/
def NearbyMark (S : Sample R3 χ) (J ρ : ℝ) (s : Finset S.label) :=
  ∃ i ∈ S.M, ‖S.X i‖ ≤ J*‖S.X s‖ ∧ ‖S.X s‖ ≤ J*‖S.X i‖ ∧
    S.d i ≤ ρ*S.d s ∧ ‖view S i-view S s‖ ≤ ρ*aperture S s

def Alone (J ρ : ℝ) (S : Sample R3 χ) :=
  ∀ s ∈ S.M, ¬NearbyMark S J ρ s

/-- The conclusion of the comparison survives removing the smaller
mark. In particular we need not carry its label into the counting tests. -/
def Tracks (ρ θ : ℝ) (S : Sample R3 χ) :=
  ∀ s ∈ S.M, ∀ j ∈ S.M, ‖S.X s‖ ≤ 8*‖S.X j‖ →
    ∀ x ∈ j, ‖(S.L x).p‖ ≤ ρ*S.d s → ‖S.Q j x‖ ≤ ρ*S.d j →
      ‖view S s-view S j‖ ≤ θ*(aperture S s+aperture S j)

theorem Alone.sub (a : Alone J ρ S) (f : F ⊆ S.M) : Alone J ρ (S.within F f) := by
  rintro s hs ⟨i,hi,t⟩
  exact a _ (f hs) ⟨i,f hi,t⟩

theorem Tracks.sub (a : Tracks ρ θ S) (f : F ⊆ S.M) : Tracks ρ θ (S.within F f) :=
  fun _ hs _ hj => a _ (f hs) _ (f hj)

theorem one_track (w : Window A H S) (pa : 0 < A) (large : 1 ≤ J) (p : 0 < ρ)
    (low : (1+201*J*reach (8*J) A)*ρ ≤ θ)
    (hs : s ∈ S.M) (a : NearbyMark S J ρ s)
    (hj : j ∈ S.M) (ord : ‖S.X s‖ ≤ 8*‖S.X j‖)
    (hx : x ∈ j) (off : ‖(S.L x).p‖ ≤ ρ*S.d s) (foot : ‖S.Q j x‖ ≤ ρ*S.d j) :
    ‖view S s-view S j‖ ≤ θ*(aperture S s+aperture S j) := by
  obtain ⟨i,hi,u,v,size,close⟩ := a
  have pi := w.good _ hi
  have ps := w.good _ hs
  have pj := w.good _ hj
  let L := aperture S s+aperture S j
  let R := 201*J*ρ*L
  have pJ : 0 < J := by linarith only [large]
  have l : 0 < L := add_pos ps.ap pj.ap
  have d : 201*(ρ*S.d s) ≤ R*‖S.X i‖ := by
    have b : S.d s ≤ J*‖S.X i‖*L := ps.spread.symm.le.trans
      (mul_le_mul v (le_add_of_nonneg_right pj.ap.le) ps.ap.le (mul_pos pJ pi.length).le)
    unfold R
    linarith only [mul_le_mul_of_nonneg_left b p.le]
  have sight : Sight S i j x (8*J) R := by
    refine ⟨pi,pj.mem,pj.length,hx,w.cap _ hi _ hj,?_,?_,foot.trans ?_,?_⟩
    · linarith only [mul_le_mul_of_nonneg_left ord pJ.le,u]
    · linarith only [off,d,mul_pos p ps.pd]
    · have h : aperture S j ≤ 201*J*L := by
        have z : 1 ≤ 201*J := by linarith only [large]
        exact (le_add_of_nonneg_left ps.ap.le).trans (le_mul_of_one_le_left l.le z)
      have e := mul_le_mul_of_nonneg_right h (mul_pos p pj.length).le
      unfold R
      linarith only [e,congrArg (fun y => ρ*y) pj.spread]
    · linarith only [d,size]
  have b := sight.angle (w.turn _ hi) (by positivity) pa
  have t := norm_sub_le_norm_sub_add_norm_sub (view S s) (view S i) (view S j)
  rw [norm_sub_rev (view S s) (view S i)] at t
  change _ ≤ θ*L
  have f : aperture S s ≤ L := le_add_of_nonneg_right pj.ap.le
  unfold R at b
  linarith only [t,close,b,mul_le_mul_of_nonneg_right low l.le,mul_le_mul_of_nonneg_left f p.le]

end
end Voronoi.Nearby
