import Voronoi.Exponent.Independence

/-!
# Exact comparison polynomials

The individual quadratic gap is in coordinates relative to the center
of the chart. The estimates use the two residuals at that center.
The directions can always be signed separately for each comparison.
-/

namespace Voronoi.Exponent.Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Difference of two rescaled line scores, with its constant and
linear coefficients taken at the reference point. -/
structure Quad (E : Type*) where
  c : ℝ
  g : E
  v : E
  w : E

namespace Quad

variable (G : Quad E)

noncomputable def p := ‖G.g‖
noncomputable def s := ‖G.v-G.w‖
noncomputable def V := avg G.v G.w
noncomputable def W := unitDiff G.v G.w
noncomputable def H := hess G.v G.w
noncomputable def grad (z : E) := G.g + G.H z
noncomputable def value (z : E) := G.c + inner ℝ G.g z + inner ℝ (G.H z) z / 2

theorem gradient_zero : G.grad 0 = G.g := by simp [grad,H,hess,axis]

theorem eval (z : E) :
    G.value z = G.c + inner ℝ G.g z + ((inner ℝ G.v z)^2 - (inner ℝ G.w z)^2)/2 := by
  rw [value,H,hess_bilinear]

theorem midpoint (z : E) :
    2*G.value z = 2*G.c + inner ℝ (G.g + G.grad z) z := by
  rw [value,grad,inner_add_left,inner_add_left]
  ring

theorem secant (z y : E) :
    2*(G.value z - G.value y) = inner ℝ (G.grad z + G.grad y) (z-y) := by
  simp only [value,grad,inner_add_left,inner_sub_right,H,symmetric G.v G.w y z]
  ring

theorem derivative {q : ℝ → E} {t : ℝ} {a : E} (hp : HasDerivAt q a t) :
    HasDerivAt (fun r => G.value (q r)) (inner ℝ (G.grad (q t)) a) t := by
  have d (v : E) := HasDerivAt.inner ℝ (hasDerivAt_const t v) hp
  have qd := ((d G.g).const_add G.c).add ((((d G.v).pow 2).sub ((d G.w).pow 2)).div_const 2)
  convert qd using 1
  · funext r; exact G.eval _
  · simp [grad,H,hess,axis,inner_add_left,inner_sub_left,real_inner_smul_left]
    ring

end Quad

/-- Proximity to the reference direction includes a lower length bound. -/
def Aligned (N A : E) (K ξ : ℝ) : Prop := ∃ r : ℝ, 1 ≤ K*r ∧ ‖A-r • N‖ ≤ ξ

variable {K ξ : ℝ} {N A B : E}

theorem Aligned.mean (h : Aligned N A K ξ) (g : Aligned N B K ξ) :
    Aligned N (avg A B) K ξ := by
  obtain ⟨r,rk,ra⟩ := h
  obtain ⟨s,sk,sb⟩ := g
  refine ⟨(r+s)/2,by linarith,?_⟩
  have eq : avg A B - ((r+s)/2) • N = avg (A-r • N) (B-s • N) := by
    unfold avg
    module
  rw [eq]
  exact avg_norm ra sb

theorem Aligned.coord (h : Aligned N A K ξ) (pk : 0 < K) (z : E) :
    |inner ℝ z N| ≤ K*(|inner ℝ z A| + ‖z‖*ξ) := by
  obtain ⟨r,rk,ra⟩ := h
  have pr : 0 < r := pos_of_mul_pos_right (zero_lt_one.trans_le rk) pk.le
  have a := (abs_real_inner_le_norm z (A-r • N)).trans
    (mul_le_mul_of_nonneg_left ra (norm_nonneg _))
  rw [inner_sub_right,real_inner_smul_right] at a
  have b := abs_sub (inner ℝ z A) (inner ℝ z A-r*inner ℝ z N)
  rw [sub_sub_cancel,abs_mul,abs_of_pos pr] at b
  linarith only [mul_le_mul_of_nonneg_left a pk.le,mul_le_mul_of_nonneg_left b pk.le,
    mul_le_mul_of_nonneg_right rk (abs_nonneg (inner ℝ z N))]

/-- The properties used from a physical comparison. -/
structure Geometry (G : Quad E) (N : E) (K ξ : ℝ) : Prop where
  big : 1 ≤ K
  err : 0 ≤ ξ
  pp : 0 < G.p
  left : ‖G.v‖ ≤ K
  right : ‖G.w‖ ≤ K
  dual : ∃ L, Dual L G.V G.W
  linear : |inner ℝ G.g N| ≤ K*(|G.c|+G.p*ξ)
  average : |inner ℝ G.V N| ≤ K*(G.p/2 + K*ξ)
  change : G.s * |inner ℝ G.W N| ≤ K*(G.p + G.s*ξ)

/-- A site comparison has all these properties with no assumption
that the reference point lies on its bisector. -/
theorem realize (s : Scale E) (i j : Site E) (Y : E) (big : 1 ≤ K) (err : 0 ≤ ξ)
    (left : ‖s.v i‖ ≤ K) (right : ‖s.v j‖ ≤ K)
    (ai : Aligned N (s.A i Y) K ξ) (aj : Aligned N (s.A j Y) K ξ)
    (skew : i.foot (s.physical Y) ≠ j.foot (s.physical Y)) :
    ∃ G : Quad E, Geometry G N K ξ ∧
      (∀ z, G.value z = s.f i (Y+z) - s.f j (Y+z)) ∧
      (∀ z, G.grad z = s.Q i (Y+z) - s.Q j (Y+z)) := by
  obtain ⟨w,nw,unit,acute,same,dot⟩ := signed s i j
  let G : Quad E := ⟨s.f i Y - s.f j Y,s.Q i Y - s.Q j Y,s.v i,w⟩
  have pk := zero_lt_one.trans_le big
  have pw : ‖w‖ ≤ K := nw.trans_le right
  have dif := (s.chord_norm i j Y).symm.trans_le (s.contract _)
  have size : 0 < G.p :=
    (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr skew)) s.pos).trans_le dif
  have ew : |inner ℝ w (s.A i Y)| ≤ G.p :=
    (dot (s.A i Y)).trans_le (s.vA_bound i j Y)
  refine ⟨G,⟨big,err,size,left,pw,⟨_,dual s (s.normPv i) unit acute⟩,?_,?_,?_⟩,?_,?_⟩
  · have eq : G.c = inner ℝ G.g (avg (s.A i Y) (s.A j Y)) := by
      change s.f i Y - s.f j Y = inner ℝ (s.Q i Y - s.Q j Y) _
      rw [s.gap,avg,real_inner_smul_right]
      ring
    rw [eq]
    exact (ai.mean aj).coord pk _
  · have e : |inner ℝ G.V (s.A i Y)| ≤ G.p/2 := by
      change |inner ℝ (avg (s.v i) w) (s.A i Y)| ≤ _
      rw [avg,real_inner_smul_left,inner_add_left,s.vA_self,zero_add,abs_mul,
        abs_of_pos (by norm_num : (0:ℝ)<1/2)]
      linarith only [ew]
    exact (ai.coord pk G.V).trans (mul_le_mul_of_nonneg_left
      (add_le_add e (mul_le_mul_of_nonneg_right (avg_norm left pw) err)) pk.le)
  · have e : |inner ℝ (G.v-G.w) (s.A i Y)| ≤ G.p := by
      rw [inner_sub_left]
      change |inner ℝ (s.v i) (s.A i Y) - inner ℝ w (s.A i Y)| ≤ _
      rwa [s.vA_self,zero_sub,abs_neg]
    by_cases ne : G.v = G.w
    · simp [Quad.s,ne,mul_nonneg pk.le size.le]
    have p := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
    unfold Quad.s Quad.W unitDiff
    rw [real_inner_smul_left,abs_mul,abs_of_pos (inv_pos.mpr p),
      ← mul_assoc,mul_inv_cancel₀ p.ne',one_mul]
    exact (ai.coord pk _).trans (mul_le_mul_of_nonneg_left (add_le_add_left e _) pk.le)
  · intro z
    have e : (inner ℝ w z)^2 = (inner ℝ (s.v j) z)^2 := by
      rw [← sq_abs, dot, sq_abs]
    rw [Quad.eval,s.score_shift,s.score_shift]
    dsimp only [G]
    rw [inner_sub_left,e]
    ring
  · intro z
    rw [Quad.grad,s.gradient_shift,s.gradient_shift]
    simp only [Quad.H,hess,G,same]
    unfold axis
    abel

end Voronoi.Exponent.Local
