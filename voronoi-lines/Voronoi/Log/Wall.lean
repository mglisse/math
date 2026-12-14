import Voronoi.Log.StrictSplit

/-!
# Projections of signed feet and affine interpolation between two planes
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
structure Wall (E : Type) where
  normal : E
  offset : ℝ

namespace Wall

open Set Split Exponent.Nearest LiftedSlice
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {U V W P Q : E} {a b c d t u : ℝ} {r : Bool} {i j : Site E}

def Splits (M : Wall E) (P Q : E) :=
  M.offset < inner ℝ P M.normal ∧ inner ℝ Q M.normal < M.offset

noncomputable def orient (r : Bool) (x : E) := if r then x else -x

noncomputable def plane (r : Bool) (V : E) (b : ℝ) : Wall E := ⟨orient r V,orient r b⟩

theorem plane_splits (z : Across r (inner ℝ P V) c (inner ℝ Q V)) :
    (plane r V c).Splits P Q := by
  cases r
  · simpa [Splits,plane,orient,inner_neg_right] using
      (show inner ℝ P V < c ∧ c < inner ℝ Q V from z)
  · exact And.symm z

theorem affine (a b : ℝ) (h : t ∈ Set.uIcc c d) :
    a + t*b ∈ Set.uIcc (a + c*b) (a + d*b) := by
  rw [Set.mem_uIcc] at h ⊢
  rcases h with ⟨l,r⟩|⟨l,r⟩ <;> rcases le_total 0 b with p|p
  · exact .inl ⟨add_le_add_right (mul_le_mul_of_nonneg_right l p) _,
      add_le_add_right (mul_le_mul_of_nonneg_right r p) _⟩
  · exact .inr ⟨add_le_add_right (mul_le_mul_of_nonpos_right r p) _,
      add_le_add_right (mul_le_mul_of_nonpos_right l p) _⟩
  · exact .inr ⟨add_le_add_right (mul_le_mul_of_nonneg_right l p) _,
      add_le_add_right (mul_le_mul_of_nonneg_right r p) _⟩
  · exact .inl ⟨add_le_add_right (mul_le_mul_of_nonpos_right r p) _,
      add_le_add_right (mul_le_mul_of_nonpos_right l p) _⟩

theorem shifted (k : ℝ) (h : t ∈ Set.uIcc c d) :
    t-k ∈ Set.uIcc (c-k) (d-k) := by
  simpa only [mul_one,add_comm,sub_eq_add_neg] using affine (-k) 1 h

theorem project (i : Site E) (V : E) (h : t ∈ Set.uIcc c d) :
    inner ℝ (i.atStation t) V ∈ Set.uIcc
      (inner ℝ (i.atStation c) V) (inner ℝ (i.atStation d) V) := by
  simp only [Site.atStation,inner_add_left,real_inner_smul_left]
  exact affine _ _ h

theorem vertex_range {A : α → Site E} {s : α → Bool} {x : α} (V : E)
    (allowed : P ∈ half A s x) (le : a ≤ ‖P‖^2) (ge : ‖P‖^2 ≤ b) :
    inner ℝ P V ∈ Set.uIcc (inner ℝ (vertex A s a x) V) (inner ℝ (vertex A s b x) V) := by
  have eq := LiftedSlice.unique P allowed rfl
  rw [eq]
  refine project _ _ ?_
  have l := Real.sqrt_le_sqrt (sub_le_sub_right le (‖(A x).p‖^2))
  have g := Real.sqrt_le_sqrt (sub_le_sub_right ge (‖(A x).p‖^2))
  simp only [signed,Set.mem_uIcc]
  by_cases z : s x = true
  · simp only [z,if_true]
    exact .inl ⟨l,g⟩
  · simp only [if_neg z]
    exact .inr ⟨neg_le_neg g,neg_le_neg l⟩

noncomputable def place (i : Site E) (V : E) (t : ℝ) :=
  i.atStation ((t-inner ℝ i.p V)/inner ℝ i.u V)

theorem position (ne : inner ℝ i.u V ≠ 0) (t : ℝ) :
    inner ℝ (place i V t) V = t := by
  rw [place,Site.atStation,inner_add_left,real_inner_smul_left,div_mul_cancel₀ _ ne]
  ring

theorem own (ne : inner ℝ i.u V ≠ 0) (s : ℝ) :
    place i V (inner ℝ (i.atStation s) V) = i.atStation s := by
  rw [place]
  simp only [Site.atStation,inner_add_left,real_inner_smul_left,add_sub_cancel_left,
    mul_div_cancel_right₀ _ ne]

theorem within (ne : inner ℝ i.u V ≠ 0) (W : E)
    (h : inner ℝ (i.atStation u) V ∈ Set.uIcc a b) :
    inner ℝ (i.atStation u) W ∈ Set.uIcc (inner ℝ (place i V a) W)
      (inner ℝ (place i V b) W) := by
  rw [← own ne u]
  refine project _ _ ?_
  simpa only [zero_add,div_eq_mul_inv] using
    affine 0 (inner ℝ i.u V)⁻¹ (shifted (inner ℝ i.p V) h)

theorem above {t : ℝ} (h : t ∈ Set.uIcc a b) (p : c < a) (q : c < b) : c < t :=
  (Set.mem_uIcc.mp h).elim (fun l => p.trans_le l.1) fun r => q.trans_le r.1

theorem below {t : ℝ} (h : t ∈ Set.uIcc a b) (p : a < c) (q : b < c) : t < c :=
  (Set.mem_uIcc.mp h).elim (fun l => l.2.trans_lt q) fun r => r.2.trans_lt p

noncomputable def tilted (V W : E) (r : Bool) (a b c d : ℝ) : Wall E :=
  let m := (d-c)/(b-a)
  plane r (W-m • V) (c-m*a)

theorem at_cuts {s : ℝ} (away : inner ℝ i.u V ≠ 0) (ne : a ≠ b)
    (low : inner ℝ (i.atStation s) V ∈ Set.uIcc a b) (W : E) (c d : ℝ) :
    let m := (d-c)/(b-a)
    inner ℝ (i.atStation s) (W-m • V) - (c-m*a) ∈
      Set.uIcc (inner ℝ (place i V a) W - c) (inner ℝ (place i V b) W - d) := by
  intro m
  have p := shifted (c-m*a) (within away (W-m • V) low)
  have e : m*(b-a) = d-c := div_mul_cancel₀ _ (sub_ne_zero.mpr ne.symm)
  have eq (z : ℝ) : inner ℝ (place i V z) (W-m • V) =
      inner ℝ (place i V z) W-m*z := by
    rw [inner_sub_right,real_inner_smul_right,position away]
  rw [eq,eq,show inner ℝ (place i V a) W - m*a - (c-m*a) =
      inner ℝ (place i V a) W - c by ring,
    show inner ℝ (place i V b) W - m*b - (c-m*a) =
      inner ℝ (place i V b) W - d by linarith only [e]] at p
  exact p

theorem tilt {s : ℝ} (xi : inner ℝ i.u V ≠ 0) (yj : inner ℝ j.u V ≠ 0)
    (ne : a ≠ b) (low : inner ℝ (i.atStation s) V ∈ Set.uIcc a b)
    (high : inner ℝ (j.atStation t) V ∈ Set.uIcc a b)
    (left : Across r (inner ℝ (place i V a) W) c (inner ℝ (place j V a) W))
    (right : Across r (inner ℝ (place i V b) W) d (inner ℝ (place j V b) W)) :
    (tilted V W r a b c d).Splits (i.atStation s) (j.atStation t) := by
  have x := at_cuts xi ne low W c d
  have y := at_cuts yj ne high W c d
  apply plane_splits
  unfold Across at left right ⊢
  split at left <;> rename_i eq
  · rw [if_pos eq] at right ⊢
    exact ⟨sub_neg.mp (below y (sub_neg.mpr left.1) (sub_neg.mpr right.1)),
      sub_pos.mp (above x (sub_pos.mpr left.2) (sub_pos.mpr right.2))⟩
  · rw [if_neg eq] at right ⊢
    exact ⟨sub_neg.mp (below x (sub_neg.mpr left.1) (sub_neg.mpr right.1)),
      sub_pos.mp (above y (sub_pos.mpr left.2) (sub_pos.mpr right.2))⟩

theorem slab {x x₁ x₂ y y₁ y₂ : ℝ}
    (l : Across r x₁ a y₁) (h : Across r x₂ b y₂)
    (p : x ∈ Set.uIcc x₁ x₂) (q : y ∈ Set.uIcc y₁ y₂) :
    Across r x a y ∨ Across r x b y ∨
    (a ≠ b ∧ x ∈ Set.uIcc a b ∧ y ∈ Set.uIcc a b) := by
  by_cases e : a = b
  · subst b
    left
    cases r
    · exact ⟨below p l.1 h.1,above q l.2 h.2⟩
    · exact ⟨below q l.1 h.1,above p l.2 h.2⟩
  suffices (Across r x a y ∨ Across r x b y ∨ (x ∈ Set.uIcc a b ∧ y ∈ Set.uIcc a b)) from
    this.imp_right fun h => h.imp_right fun s => ⟨e,s⟩
  have work {x y x₁ x₂ y₁ y₂ : ℝ} (p : x ∈ Set.uIcc x₁ x₂) (q : y ∈ Set.uIcc y₁ y₂)
      (l : x₁ < a ∧ a < y₁) (h : x₂ < b ∧ b < y₂) :
      (x < a ∧ a < y) ∨ (x < b ∧ b < y) ∨ x ∈ Set.uIcc a b ∧ y ∈ Set.uIcc a b := by
    rcases le_total a b with ab|ba
    · have xb := below p (l.1.trans_le ab) h.1
      have ay := above q l.2 (ab.trans_lt h.2)
      rcases lt_or_ge x a with xa|xa
      · exact .inl ⟨xa,ay⟩
      rcases lt_or_ge b y with by'|by'
      · exact .inr (.inl ⟨xb,by'⟩)
      rw [Set.uIcc_of_le ab]
      exact .inr (.inr ⟨⟨xa,xb.le⟩,ay.le,by'⟩)
    · have xa := below p l.1 (h.1.trans_le ba)
      have by' := above q (ba.trans_lt l.2) h.2
      rcases lt_or_ge x b with xb|xb
      · exact .inr (.inl ⟨xb,by'⟩)
      rcases lt_or_ge a y with ay|ay
      · exact .inl ⟨xa,ay⟩
      rw [Set.uIcc_comm,Set.uIcc_of_le ba]
      exact .inr (.inr ⟨⟨xb,xa.le⟩,by'.le,ay⟩)
  cases r
  · exact work p q l h
  · exact (work q p l h).imp_right fun z => z.imp_right And.symm

noncomputable def options (V W : E) (r s : Bool) (a b c d : ℝ) : Fin 3 → Wall E :=
  ![plane r V a,plane r V b,tilted V W s a b c d]

theorem split {x₁ x₂ y₁ y₂ : ℝ} {s : Bool}
    (xi : inner ℝ i.u V ≠ 0) (yj : inner ℝ j.u V ≠ 0)
    (l : Across r x₁ a y₁) (h : Across r x₂ b y₂)
    (p : inner ℝ (i.atStation u) V ∈ Set.uIcc x₁ x₂)
    (q : inner ℝ (j.atStation t) V ∈ Set.uIcc y₁ y₂)
    (left : Across s (inner ℝ (place i V a) W) c (inner ℝ (place j V a) W))
    (right : Across s (inner ℝ (place i V b) W) d (inner ℝ (place j V b) W)) :
    ∃ k, (options V W r s a b c d k).Splits (i.atStation u) (j.atStation t) := by
  rcases slab l h p q with l|h|⟨ne,o,n⟩
  · exact ⟨0,plane_splits l⟩
  · exact ⟨1,plane_splits h⟩
  · exact ⟨2,tilt xi yj ne o n left right⟩

end Wall

end Voronoi.Log
