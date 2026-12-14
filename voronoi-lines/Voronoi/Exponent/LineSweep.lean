import Voronoi.Exponent.Nearest
import Voronoi.Exponent.SliceGraph

/-!
# Sweeps of strict winning pairs of skew lines

Only labels of the test graph are used. A signed station chooses
a closed half-line and hence at most one point of the slicing level.
The opposite point on any one of these lines is an omitted pole.
-/

namespace Voronoi.Exponent.LiftedSlice

open Set Nearest

variable {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : α → Site E} {V : Finset α} {G : α → α → Prop}
variable {s : α → Bool} {i j : α} {L : ℝ} {X Y : E}

def side (b : Bool) (x : ℝ) : Prop := if b then 0 ≤ x else x ≤ 0

def half (A : α → Site E) (s : α → Bool) (i : α) : Set E :=
  {P | ∃ t, side (s i) t ∧ (A i).atStation t = P}

def points (A : α → Site E) (V : Finset α) : Set E :=
  {P | ∃ i ∈ V, ∃ t, (A i).atStation t = P}

theorem disjoint (sk : Skew A) (s : α → Bool) (n : i ≠ j) :
    Disjoint (half A s i) (half A s j) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨t,_,rfl⟩ ⟨u,_,e⟩
  exact sk.disjoint _ _ n t u e.symm

noncomputable def signed (b : Bool) (r : ℝ) := if b then Real.sqrt r else -Real.sqrt r

noncomputable def vertex (A : α → Site E) (s : α → Bool) (L : ℝ) (i : α) :=
  (A i).atStation (signed (s i) (L-‖(A i).p‖^2))

theorem unique (P : E) (h : P ∈ half A s i) (e : ‖P‖^2 = L) :
    P = vertex A s L i := by
  obtain ⟨t,d,rfl⟩ := h
  rw [Site.station_norm] at e
  have eq : L-‖(A i).p‖^2 = t^2 := by linarith
  rw [vertex,eq,signed,Real.sqrt_sq_eq_abs]
  unfold side at d
  split
  · next g => rw [if_pos g] at d; rw [abs_of_nonneg d]
  · next g => rw [if_neg g] at d; rw [abs_of_nonpos d,neg_neg]

theorem pole (sk : Skew A) (s : α → Bool) (hi : i ∈ V) (low : ‖(A i).p‖^2 < L) :
    ∃ P ∈ points A V, ‖P‖^2 = L ∧ ∀ j ∈ V, P ∉ half A s j := by
  let t := -signed (s i) (L-‖(A i).p‖^2)
  have p := Real.sqrt_pos.mpr (sub_pos.mpr low)
  have opposite : ¬side (s i) t := by
    unfold side t signed
    split <;> linarith
  refine ⟨_,⟨i,hi,t,rfl⟩,?_,?_⟩
  · rw [Site.station_norm]
    have eq : t^2 = L-‖(A i).p‖^2 := by
      unfold t signed
      split <;> simp only [neg_sq,Real.sq_sqrt (sub_pos.mpr low).le]
    linarith
  · rintro j _ ⟨u,g,e⟩
    by_cases same : j = i
    · subst j
      have h := congrArg (A i).station e
      rw [Site.station_at,Site.station_at] at h
      exact opposite (h ▸ g)
    · exact sk.disjoint _ _ same u t e

structure Win (A : α → Site E) (V : Finset α) (s : α → Bool) (i j : α) (X : E) : Prop where
  left : i ∈ V
  right : j ∈ V
  diff : i ≠ j
  tie : (A i).score X = (A j).score X
  strict : ∀ k ∈ V, k ≠ i → k ≠ j → (A k).score X < (A i).score X
  first : side (s i) ((A i).station X)
  second : side (s j) ((A j).station X)

namespace Win

variable (w : Win A V s i j X)

include w in
theorem best (k : α) (hk : k ∈ V) : (A k).score X ≤ (A i).score X := by
  by_cases a : k = i
  · rw [a]
  by_cases b : k = j
  · rw [b,w.tie]
  exact (w.strict k hk a b).le

noncomputable def chord (w : Win A V s i j X) (sk : Skew A) : Chord (points A V) where
  a := (A i).foot X
  b := (A j).foot X
  X := X
  P := (A i).score X
  ha := ⟨i,w.left,_,rfl⟩
  hb := ⟨j,w.right,_,rfl⟩
  distinct := sk.feet w.diff X
  bound := by
    rintro _ ⟨k,hk,t,rfl⟩
    linarith only [w.best k hk,(A k).power_at X t,sq_nonneg (t-(A k).station X)]
  first := by linarith only [(A i).power X]
  second := by linarith only [(A j).power X,w.tie]
  exhaustive := by
    rintro _ ⟨k,hk,t,rfl⟩ e
    have d := w.best k hk
    have gap := (A k).power_at X t
    have sq : (t-(A k).station X)^2 = 0 := by
      linarith only [d,gap,e,sq_nonneg (t-(A k).station X)]
    have tie : (A k).score X = (A i).score X := by linarith only [gap,sq,e]
    rw [sub_eq_zero.mp (sq_eq_zero_iff.mp sq)]
    by_cases a : k = i
    · exact .inl (by rw [a]; rfl)
    by_cases b : k = j
    · exact .inr (by rw [b]; rfl)
    exact (w.strict k hk a b).ne tie |>.elim

end Win

theorem foot_continuous (a : Site E) : Continuous a.foot := by
  unfold Site.foot Site.atStation Site.station
  fun_prop

theorem sweep (sk : Skew A) (path : JoinedIn {Z | Win A V s i j Z} X Y)
    (lo : ‖(A i).foot X‖^2 < L ∧ ‖(A j).foot X‖^2 < L)
    (hi : L < ‖(A i).foot Y‖^2 ∧ L < ‖(A j).foot Y‖^2) :
    Sweep (points A V) (half A s) L i j := by
  obtain ⟨γ,h⟩ := path
  have win (t : ℝ) : Win A V s i j (γ.extend t) := by
    have mem : γ.extend t ∈ range γ := by rw [← γ.extend_range]; exact ⟨t,rfl⟩
    obtain ⟨u,e⟩ := mem
    rw [← e]
    exact h u
  let C (t : ℝ) := (win t).chord sk
  refine ⟨C,(foot_continuous (A i)).comp γ.continuous_extend,
    (foot_continuous (A j)).comp γ.continuous_extend,fun t _ =>
      ⟨⟨_,(win t).first,rfl⟩,⟨_,(win t).second,rfl⟩⟩,?_,?_⟩
  · simpa only [C,Win.chord,Path.extend_zero] using lo
  · simpa only [C,Win.chord,Path.extend_one] using hi

theorem line_plane (f : Frame E) (sk : Skew A) (low : ∃ i ∈ V, ‖(A i).p‖^2 < L)
    (paths : ∀ i ∈ V, ∀ j ∈ V, G i j → ∃ X Y,
      JoinedIn {Z | Win A V s i j Z} X Y ∧
      (‖(A i).foot X‖^2 < L ∧ ‖(A j).foot X‖^2 < L) ∧
      (L < ‖(A i).foot Y‖^2 ∧ L < ‖(A j).foot Y‖^2)) :
    Nonempty (Plane.GraphImage G V ℂ) := by
  obtain ⟨i,hi,lo⟩ := low
  obtain ⟨P,mem,lev,away⟩ := pole sk s hi lo
  have o : (A i).p ∈ points A V := ⟨i,hi,0,by simp [Site.atStation]⟩
  refine plane f o lo mem lev away (fun _ _ _ _ n => disjoint sk s n)
    (Z:=vertex A s L) (fun _ _ => unique) ?_
  intro a ha b hb edge
  obtain ⟨X,Y,p,small,big⟩ := paths _ ha _ hb edge
  exact sweep sk p small big

end Voronoi.Exponent.LiftedSlice
