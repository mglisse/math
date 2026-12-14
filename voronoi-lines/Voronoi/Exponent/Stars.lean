import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# An explicit straight-line embedding in the angular test

Labels are identified with their distinct real ranks. The hypotheses
on the heights of the edges are the conclusions of (15) and §4.4.
Each star is drawn with external slopes of magnitude exp(b).
-/

namespace Voronoi.Exponent.Angular

open Set

/-- The order on edges, the offset rank split and the two height
tests of §4.3–4.4. The scale w is the offset tolerance times t₀. -/
structure HeightTests (G : ℝ → ℝ → Prop) (p : ℝ → ℝ) (H : ℝ → ℝ → ℝ)
    (K w : ℝ) : Prop where
  big : 1 ≤ K
  wp : 0 < w
  rank : ∀ a b c d, G a b → G c d → p a ≤ p d
  orient : ∀ a b, G a b → a < b
  offset : ∀ a b, G a b → p b ≤ w*H a b
  positive : ∀ a b, G a b → 0 < H a b
  block : ∀ a b i j c, G a b → G i j → (c = i ∨ c = j) → a < c → c < b →
    p c ≤ K*w*H a b → H i j ≤ K*H a b
  separated : ∀ a b c d, G a b → G c d → a < c → c < b → b < d →
    H c d ≤ K*H a b → H a b ≤ K*H c d → False

variable {G : ℝ → ℝ → Prop} {p : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
variable {K w a b c d l r : ℝ}

theorem HeightTests.no_inner (h : HeightTests G p H K w) (left : G l b)
    (right : G r b) (other : G c d) (bd : b < d) : c ≤ l ∨ r ≤ c := by
  by_contra! contra
  obtain ⟨lc,cr⟩ := contra
  have cb := cr.trans (h.orient _ _ right)
  have st {x y : ℝ} (edge : G x y) : p y ≤ K*w*H x y := by
    linarith only [h.offset x y edge,mul_le_mul_of_nonneg_right h.big
      (mul_pos h.wp (h.positive _ _ edge)).le]
  have first := h.block l b c d c left other (Or.inl rfl) lc cb
    ((h.rank _ _ _ _ other left).trans (st left))
  have second := h.block c d r b r other right (Or.inl rfl) cr ((h.orient _ _ right).trans bd)
    ((h.rank _ _ _ _ right other).trans (st other))
  have small : p b ≤ K*w*H c d := by
    linarith only [h.offset _ _ right,mul_le_mul_of_nonneg_left second h.wp.le]
  have third := h.block c d l b b other left (Or.inr rfl) cb bd small
  exact h.separated l b c d left other lc cb bd first third

/-- Endpoints of the intervals enclosing the stars. A star with only one
neighbor may extend the right endpoint to the next base vertex. -/
structure Extrema (G : ℝ → ℝ → Prop) (l r : ℝ → ℝ) : Prop where
  lower : ∀ a b, G a b → G (l b) b
  upper : ∀ a b, G a b → G (r b) b ∨ (∀ c d, G c d → c ≤ l b ∨ r b ≤ c)
  wide : ∀ a b, G a b → l b < r b
  covers : ∀ a b, G a b → a ∈ Icc (l b) (r b)

theorem extrema (finite : ∀ b, {x | G x b}.Finite)
    (degree : ∀ a b, G a b → ∃ x, G x b ∧ x ≠ a) : ∃ l r, Extrema G l r := by
  have pick (b : ℝ) : ∃ L R : ℝ, ∀ a, G a b →
      G L b ∧ G R b ∧ L < R ∧ a ∈ Icc L R := by
    by_cases h : {x | G x b}.Nonempty
    · obtain ⟨L,hl⟩ := (finite b).isCompact.exists_isLeast h
      obtain ⟨R,hr⟩ := (finite b).isCompact.exists_isGreatest h
      obtain ⟨x,gx,ne⟩ := degree L b hl.1
      have strict : L < R := (lt_of_le_of_ne (hl.2 gx) ne.symm).trans_le (hr.2 gx)
      exact ⟨L,R,fun a g => ⟨hl.1,hr.1,strict,hl.2 g,hr.2 g⟩⟩
    · exact ⟨0,0,fun a g => (h ⟨a,g⟩).elim⟩
  choose L R h using pick
  exact ⟨L,R,fun a b g => (h b a g).1,fun a b g => Or.inl (h b a g).2.1,
    fun a b g => (h b a g).2.2.1,fun a b g => (h b a g).2.2.2⟩

theorem gap_right {U : Set ℝ} (finite : U.Finite) (x : ℝ) :
    ∃ r : ℝ, x < r ∧ ∀ y ∈ U, y ≤ x ∨ r ≤ y := by
  by_cases ne : (U ∩ Ioi x).Nonempty
  · obtain ⟨r,h⟩ := (finite.inter_of_left _).isCompact.exists_isLeast ne
    exact ⟨r,h.1.2,fun y hy => (le_or_gt y x).imp_right fun lt => h.2 ⟨hy,lt⟩⟩
  · exact ⟨x+1,by linarith,fun y hy => .inl (le_of_not_gt fun h => ne ⟨y,hy,h⟩)⟩

theorem finite_stars (finite : {x | ∃ b, G x b}.Finite) : ∃ l r, Extrema G l r := by
  have pick (b : ℝ) : ∃ L R : ℝ, ∀ a, G a b →
      G L b ∧ (G R b ∨ (∀ c d, G c d → c ≤ L ∨ R ≤ c)) ∧ L < R ∧ a ∈ Icc L R := by
    by_cases h : {x | G x b}.Nonempty
    · have set : {x | G x b}.Finite := finite.subset (fun _ hx => ⟨b,hx⟩)
      obtain ⟨L,hl⟩ := set.isCompact.exists_isLeast h
      obtain ⟨R,hr⟩ := set.isCompact.exists_isGreatest h
      rcases (hl.2 hr.1).eq_or_lt with same|lt
      · obtain ⟨r,lt,gap⟩ := gap_right finite L
        exact ⟨L,r,fun a g => ⟨hl.1,.inr (fun c d cd => gap c ⟨d,cd⟩),
          lt,hl.2 g, (hr.2 g).trans (same.ge.trans lt.le)⟩⟩
      · exact ⟨L,R,fun a g => ⟨hl.1,.inl hr.1,lt,hl.2 g,hr.2 g⟩⟩
    · exact ⟨0,0,fun a g => (h ⟨a,g⟩).elim⟩
  choose L R h using pick
  exact ⟨L,R,fun a b g => (h b a g).1,fun a b g => (h b a g).2.1,
    fun a b g => (h b a g).2.2.1,fun a b g => (h b a g).2.2.2⟩

noncomputable def apex (l r : ℝ → ℝ) (b : ℝ) : ℝ × ℝ :=
  ((l b + r b)/2, (r b - l b)/2 * Real.exp b)

/-- A straight segment from (a,0) to the apex of b. -/
noncomputable def segment (B : ℝ → ℝ × ℝ) (a b t : ℝ) : ℝ × ℝ :=
  ((1-t)*a+t*(B b).1,t*(B b).2)

def Drawing (G : ℝ → ℝ → Prop) (B : ℝ → ℝ × ℝ) : Prop :=
  (∀ a b, G a b → 0 < (B b).2) ∧
  ∀ a b c d t u, G a b → G c d → t ∈ Icc (0:ℝ) 1 → u ∈ Icc (0:ℝ) 1 →
    segment B a b t = segment B c d u →
      (t = 0 ∧ u = 0 ∧ a = c) ∨ (t = 1 ∧ u = 1 ∧ b = d) ∨
      (a = c ∧ b = d ∧ t = u)

namespace Extrema

variable {l r : ℝ → ℝ} (e : Extrema G l r)
include e

theorem positive (g : G a b) : 0 < (apex l r b).2 :=
  mul_pos (half_pos (sub_pos.mpr (e.wide _ _ g))) (Real.exp_pos b)

theorem clearance {t : ℝ} (g : G a b) (ht : t ∈ Icc (0:ℝ) 1) :
    let X := (segment (apex l r) a b t).1
    let m := t*((r b-l b)/2)
    l b + m ≤ X ∧ X ≤ r b - m ∧ a - m ≤ X ∧ X ≤ a + m := by
  obtain ⟨hl,hr⟩ := e.covers _ _ g
  have hp := sub_nonneg.mpr ht.2
  simp only [segment,apex]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hl hp]
  · linarith only [mul_le_mul_of_nonneg_left hr hp]
  · linarith only [mul_le_mul_of_nonneg_left hr ht.1]
  · linarith only [mul_le_mul_of_nonneg_left hl ht.1]

theorem disjoint (h : HeightTests G p H K w) {t u : ℝ} (ab : G a b) (cd : G c d)
    (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) (pu : 0 < u) (bd : b < d) :
    segment (apex l r) a b t ≠ segment (apex l r) c d u := by
  intro meet
  have hy := congrArg Prod.snd meet
  have hx := congrArg Prod.fst meet
  simp only [segment,apex] at hy
  have less : u*((r d-l d)/2) < t*((r b-l b)/2) := by
    apply lt_of_mul_lt_mul_right _ (Real.exp_pos b).le
    have order := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr bd)
      (mul_pos pu (half_pos (sub_pos.mpr (e.wide _ _ cd))))
    linarith only [order,hy]
  obtain ⟨lb,rb,_,_⟩ := e.clearance ab ht
  obtain ⟨_,_,lower,upper⟩ := e.clearance cd hu
  have outside : c ≤ l b ∨ r b ≤ c := by
    rcases e.upper _ _ ab with g|gap
    · exact h.no_inner (e.lower _ _ ab) g cd bd
    · exact gap c d cd
  rcases outside with lo|hi
  · linarith only [hx,less,lb,upper,lo]
  · linarith only [hx,less,rb,lower,hi]

theorem drawing (h : HeightTests G p H K w) : Drawing G (apex l r) := by
  refine ⟨fun _ _ g => e.positive g,?_⟩
  intro a b c d t u ab cd ht hu meet
  have hy := congrArg Prod.snd meet
  have hx := congrArg Prod.fst meet
  simp only [segment] at hy hx
  obtain ⟨pb,pd⟩ := And.intro (e.positive ab) (e.positive cd)
  rcases ht.1.eq_or_lt with z|pt
  · have uz : u = 0 := (mul_eq_zero.mp (show u*(apex l r d).2 = 0 by
      rw [← hy,← z,zero_mul])).resolve_right pd.ne'
    left
    exact ⟨z.symm,uz,by simpa only [← z,uz,zero_mul,sub_zero,one_mul,add_zero] using hx⟩
  have pu : 0 < u := pos_of_mul_pos_left (hy ▸ mul_pos pt pb) pd.le
  rcases lt_trichotomy b d with bd|bd|bd
  · exact (e.disjoint h ab cd ht hu pu bd meet).elim
  · subst d
    have eu := mul_right_cancel₀ pb.ne' hy
    subst u
    by_cases one : t = 1
    · exact Or.inr (Or.inl ⟨one,one,rfl⟩)
    · have eq := mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm one)) (add_right_cancel hx)
      exact Or.inr (Or.inr ⟨eq,rfl,rfl⟩)
  · exact (e.disjoint h cd ab hu ht pt bd meet.symm).elim

end Extrema

theorem straight_drawing (h : HeightTests G p H K w) (finite : ∀ b, {x | G x b}.Finite)
    (degree : ∀ a b, G a b → ∃ x, G x b ∧ x ≠ a) : ∃ B, Drawing G B := by
  obtain ⟨L,R,e⟩ := extrema finite degree
  exact ⟨_,e.drawing h⟩

end Voronoi.Exponent.Angular
