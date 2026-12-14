import Voronoi.Exponent.LocalStrip

/-!
# Physical angles from the direction of the scaled gradients

This uses a lower bound on the image of the axis itself. No tie
is needed for the estimate, even in a very anisotropic chart.
-/

namespace Voronoi.Exponent.Local

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : Scale E} {f : Frame E} {O T U W e : E} {i j k : Site E}
variable {w θ r ε t a b l m x y : ℝ}

theorem acute_image (pe : 0 < ‖e‖) (pl : 0 < l) (pm : 0 < m)
    (hU : ‖U - l • e‖ ≤ (l*‖e‖)/4) (hW : ‖W - m • e‖ ≤ (m*‖e‖)/4) :
    0 < inner ℝ U W := by
  have unit : ‖‖e‖⁻¹ • e‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pe),inv_mul_cancel₀ pe.ne']
  refine acute_cones unit (mul_pos pl pe) (mul_pos pm pe) ?_ ?_
  · rwa [smul_smul,mul_inv_cancel_right₀ pe.ne']
  · rwa [smul_smul,mul_inv_cancel_right₀ pe.ne']

theorem angle_margin (s : Scale E) (f : Frame E)
    (h : (s.D = 1 ∧ ε ≤ 1/4) ∨ 8*ε ≤ |inner ℝ s.N f.N|) :
    4*ε ≤ ‖s.P f.e‖ := by
  rcases h with ⟨eq,h⟩|h
  · have a : s.P f.e = f.e := by rw [Scale.P,eq,s.axis_apply]; simp
    rw [a,f.norme]
    linarith
  · have z := s.transverse f.eN
    rw [f.norme,f.normN,one_mul,mul_one] at z
    linarith

theorem Section.chord (h : Section s f O T i j w ε t)
    (margin : 4*ε ≤ ‖s.P f.e‖) (hy : y ∈ Icc (-w) w) (hx : x ∈ Icc (-w) w) :
    let X := s.physical (O + disp f T t y x)
    ∃ l : ℝ, 0 < l ∧
      ‖s.D⁻¹ • (i.foot X - j.foot X) - l • s.P f.e‖ ≤ l*‖s.P f.e‖/4 := by
  obtain ⟨l,pl,_,cone⟩ := h
  let Y := O + disp f T t y x
  have z := (s.contract (s.Q i Y - s.Q j Y - l • f.e)).trans (cone y hy x hx)
  rw [map_sub,map_smul,s.chord] at z
  exact ⟨l,pl,z.trans (by linarith only [mul_le_mul_of_nonneg_left margin pl.le])⟩

theorem physical_cones
    (left : ∃ l : ℝ, 0 < l ∧ ‖s.D⁻¹ • U - l • s.P f.e‖ ≤ l*‖s.P f.e‖/4)
    (right : ∃ m : ℝ, 0 < m ∧ ‖s.D⁻¹ • W - m • s.P f.e‖ ≤ m*‖s.P f.e‖/4) :
    0 < inner ℝ U W := by
  have pe : 0 < ‖s.P f.e‖ := by
    apply norm_pos_iff.mpr
    intro z
    have e := s.JP f.e
    rw [z,map_zero] at e
    simpa [← e] using f.norme
  obtain ⟨l,pl,hl⟩ := left
  obtain ⟨m,pm,hm⟩ := right
  have a := acute_image pe pl pm hl hm
  rw [real_inner_smul_left,real_inner_smul_right] at a
  exact pos_of_mul_pos_right (pos_of_mul_pos_right a (inv_pos.mpr s.pos).le)
    (inv_pos.mpr s.pos).le

variable {A B C D : Site E} {L v : ℝ}

/-- The five gap estimates that are used for interleaving edges.
The order of the four slopes is A,C,B,D. -/
structure Five (s : Scale E) (f : Frame E) (O T : E) (A B C D : Site E)
    (θ r w ε : ℝ) : Prop where
  ba : Positive s f O T B A θ r w ε
  ca : Positive s f O T C A θ r w ε
  bc : Positive s f O T B C θ r w ε
  dc : Positive s f O T D C θ r w ε
  db : Positive s f O T D B θ r w ε

def Speed (s : Scale E) (O : E) (_dir : Transverse f T a b) (B C : Site E)
    (θ r w L v : ℝ) : Prop :=
  ∀ t ∈ Icc (θ-r) (θ+r), ∀ y ∈ Icc (-w) w, ∀ x ∈ Icc (-w) w,
    let X := s.physical (O + disp f T t y x)
    B.score X = C.score X →
      |along s f a (Flow.field B C X)| ≤ L ∧ v ≤ rise s f a b (Flow.field B C X)

theorem Five.test (h : Five s f O T A B C D θ r w ε)
    (dir : Transverse f T a b) (pr : 0 < r) (pw : 0 < w)
    (small : ε ≤ 1/8) (margin : 4*ε ≤ ‖s.P f.e‖)
    (pv : 0 < v) (budget : L*(w-(-w)) < r*v)
    (velocity : Speed s O dir B C θ r w L v) :
    Box.Test (affine s O dir) A B C D θ r w L v := by
  refine ⟨pr,pv,budget,?_,?_,velocity⟩
  · intro t ht y hy
    have bar := (h.bc _ ht).barrier small pw dir hy
    exact ⟨(h.ba _ ht).up small dir hy,(h.ca _ ht).up small dir hy,
      (h.bc _ ht).up small dir hy,(h.dc _ ht).up small dir hy,(h.db _ ht).up small dir hy,
      bar.1,bar.2⟩
  · intro t ht y hy x hx
    refine ⟨fun _ _ => ?_,fun _ _ => ?_⟩
    · rw [← neg_sub,← neg_sub (C.foot _) (A.foot _),inner_neg_left,inner_neg_right,neg_neg]
      exact physical_cones ((h.ba _ ht).chord margin hy hx) ((h.ca _ ht).chord margin hy hx)
    · exact physical_cones ((h.db _ ht).chord margin hy hx) ((h.dc _ ht).chord margin hy hx)

end Voronoi.Exponent.Local
