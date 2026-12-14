import Voronoi.Perturb.Transverse

/-!
# Generic configurations are dense
-/

namespace Voronoi.Exponent

open Set Filter Finset Nearest
open scoped Classical Topology

variable {α E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L B : α → Site E} {S T U : Finset α} {i j a b : α} {x y z : E}
variable {v w : α → E} {s t : ℝ} {m n : ℕ}

theorem tilt (p q : Site R3) :
    ∃ B : ℝ → Site R3, Continuous B ∧ B 0 = p ∧
      ∀ t : ℝ, 0 < t → |inner ℝ (B t).u q.u| < 1 := by
  obtain ⟨v,d,h,g⟩ := common_normal p.u q.u
  let u (t : ℝ) := p.u + t • v
  have n (t) : ‖u t‖^2 = 1 + t^2 * ‖v‖^2 := by
    rw [show u t = p.u + t • v from rfl,norm_add_sq_real,
      real_inner_smul_right,h,p.unit,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  have pos (t) : 0 < ‖u t‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) ?_
    intro z
    have e := n t
    rw [← z] at e
    nlinarith only [e,mul_nonneg (sq_nonneg t) (sq_nonneg ‖v‖)]
  let w (t : ℝ) := Frame.direction (u t)
  have con : Continuous w := by
    have f : Continuous u := by unfold u; fun_prop
    exact (f.norm.inv₀ (fun t => (pos t).ne')).smul f
  let B (t : ℝ) : Site R3 := {
    p := p.p - inner ℝ p.p (w t) • w t
    u := w t
    unit := Frame.dir_unit (pos t)
    orth := by
      have e : ‖w t‖ = 1 := Frame.dir_unit (pos t)
      rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,e,one_pow,mul_one,sub_self] }
  refine ⟨B,Site.continuous_site (continuous_const.sub
    ((continuous_const.inner con).smul con)) con,?_,?_⟩
  · have e : w 0 = p.u := by simp [w,u,Frame.direction,p.unit]
    apply Site.ext <;> simp [B,e,p.orth]
  · intro t pt
    have b : 1 < ‖u t‖ := by
      nlinarith only [n t,norm_nonneg (u t),mul_pos (pow_pos pt 2)
        (pow_pos (norm_pos_iff.mpr d) 2)]
    change |inner ℝ (‖u t‖⁻¹ • u t) q.u| < 1
    have e : inner ℝ (u t) q.u = inner ℝ p.u q.u := by
      rw [show u t = p.u + t • v from rfl,inner_add_left,real_inner_smul_left,
        real_inner_comm q.u v,g,mul_zero,add_zero]
    rw [real_inner_smul_left,e,abs_mul,abs_of_pos (inv_pos.mpr (pos t)),inv_mul_lt_iff₀ (pos t),
      mul_one]
    exact (abs_real_inner_le_norm p.u q.u).trans_lt (by rwa [p.unit,q.unit,one_mul])

theorem angle_dense (i j : α) : Dense {L : α → Site R3 |
    i ≠ j → |inner ℝ (L i).u (L j).u| < 1} := by
  intro L
  apply mem_closure_iff_nhds.mpr
  intro V h
  obtain ⟨B,c,e,a⟩ := tilt (L i) (L j)
  let M (t : ℝ) (k : α) := if i = k then B t else L k
  have cm : Continuous M := by
    apply continuous_pi
    intro k
    unfold M
    split_ifs
    · exact c
    · exact continuous_const
  have m : M 0 = L := by
    funext k
    by_cases q : i = k <;> simp [M,e,q]
  have z : M ⁻¹' V ∈ 𝓝 0 := cm.continuousAt.preimage_mem_nhds (by rw [m]; exact h)
  obtain ⟨t,mt,pt⟩ := (((eventually_mem_set.mpr z).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Set.Ioi 0))).exists
  exact ⟨M t,mt,fun d => by simpa [M,d] using a t pt⟩

theorem angles_dense [Fintype α] : Dense {L : α → Site R3 | Angles L} := by
  have h (V : Finset (α × α)) : Dense {L : α → Site R3 | ∀ k ∈ V,
      k.1 ≠ k.2 → |inner ℝ (L k.1).u (L k.2).u| < 1} := by
    induction V using Finset.induction_on with
    | empty => simp
    | @insert k V _ ih =>
      let P := {L : α → Site R3 | k.1 ≠ k.2 → |inner ℝ (L k.1).u (L k.2).u| < 1}
      have op : IsOpen P := by
        unfold P
        by_cases e : k.1 = k.2
        · simp [e]
        simp only [e,true_implies,ne_eq,not_false_eq_true]
        exact isOpen_lt (by fun_prop) continuous_const
      apply (Dense.inter_of_isOpen_left (angle_dense k.1 k.2) ih op).mono
      intro L m i hi
      rcases Finset.mem_insert.mp hi with rfl|b
      · exact m.1
      · exact m.2 _ b
  apply (h Finset.univ).mono
  intro L m i j d
  exact abs_lt.mp (m (i,j) (mem_univ _) d)

theorem generic_dense [Fintype α] : Dense {L : α → Site R3 | Generic L} := by
  apply dense_iff_inter_open.mpr
  intro V h n
  obtain ⟨L,ang,hl⟩ := angles_dense.exists_mem_open h n
  obtain ⟨b,w,t⟩ := small_translation L (h.mem_nhds hl)
  exact ⟨_,w,t.generic ang⟩

end Voronoi.Exponent
