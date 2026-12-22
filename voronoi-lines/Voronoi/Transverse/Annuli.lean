import Voronoi.Transverse.Distance

/-!
# The two tests picked out by spatial annuli
-/

namespace Voronoi.Transverse

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α β γ ι κ : Type} {n m k b q : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3 χ} {G : TestGraph S q} {N : R3}
variable {K H ξ C c η δ M R : ℝ} {D : ℕ}
variable {τ ε B D₀ : ℝ} {u v X Y U V : R3} {i j : Finset S.label} {x y : S.label}

variable {E : Type} [MetricSpace E] {T : R3 → E}
variable {X₀ : Finset S.label → R3} {g₀ : Finset S.label → Finset S.label}
variable {w : Finset S.label → ℝ}
variable {A : Annuli b K} {P : Sample R3 χ → Prop}

/-- What the spatial reduction requires of a width and a measuring map.
A center for either test may be chosen at an actual contact. -/
structure Tasks (S : Sample R3 χ) (T : R3 → E) (w : Finset S.label → ℝ)
    (P : Sample R3 χ → Prop) (q n : ℕ) (f : ℕ → ℕ) (R : ℝ) : Prop
    extends Gauge S T w where
  local_test : ∀ i ∈ S.M, ∀ x ∈ i, ∀ F, ∀ m : F ⊆ S.M,
    (∀ j ∈ F, ∀ y ∈ j, dist (T (S.Q j y)) (T (S.Q i x)) ≤ 201*w j) →
    ∀ C : Series ((S.inUnits (S.Q i x) one_pos).within F m) w n R,
      Sparse univ C.record q (f (levels S.n))
  terminal : ∀ i ∈ S.M, ∀ x ∈ i, ∀ F, ∀ m : F ⊆ S.M, OneBand F w →
    (∀ j ∈ F, ∀ y ∈ j, dist (T (S.Q j y)) (T (S.Q i x)) ≤ 2*w j) →
    Represents P (S.within F m)

theorem Tasks.sub (p : Tasks S T w P q n f R) {F} (s : F ⊆ S.M) :
    Tasks (S.within F s) T w P q n f R :=
  ⟨p.toGauge.sub s,fun _ h _ hx _ m => p.local_test _ (s h) _ hx _ (m.trans s),
    fun _ h _ hx _ m => p.terminal _ (s h) _ hx _ (m.trans s)⟩

def observe (S : Sample R3 χ) (T : R3 → E) (w : Finset S.label → ℝ)
    (z : Finset S.label → R3) (g : Finset S.label → Finset S.label)
    (j : Finset S.label) (A : Annuli b K) (e : Bool) (t : Fin b) (x y : S.label) : Prop :=
  ∃ i, S.Hit i x y ∧
    dist (reprPt T w z g i) (reprPt T w z g j) ∈ Set.Icc (A.lo t) (A.hi t) ∧
    decide (dist (reprPt T w z g i) (reprPt T w z g j) ≤ 100*w i) = e

namespace Places
variable (a : Places S T w X₀ g₀)
include a

theorem moving (hj : j ∈ S.M) (V : Motion χ) (gap : 800 < K)
    (t₀ : Fin b) (z : Fin V.need → Fin b) (mono : StrictMono z)
    (earlier : ∀ t, t₀ < z t) (reserved : ∀ t, 10*w (g₀ j) ≤ A.lo (z t)) :
    Sparse univ (fun x y => observe S T w X₀ g₀ j A false t₀ x y ∧
      ∀ t, observe S T w X₀ g₀ j A false (z t) x y) q (V.price V.need (levels S.n)) := by
  let Y := S.inUnits (X₀ (g₀ j)) one_pos
  refine V.cover q (S:=Y) le_rfl (a:=fun t => A.lo (z t)/4)
    (z:=fun t => 2*A.hi (z t)) ?_ ?_ ?_ ?_
  · intro t; linarith only [A.lo_pos (z t)]
  · intro t; linarith only [A.lo_pos (z t),A.valid (z t)]
  · intro t u lt
    linarith only [A.gaps (mono lt),mul_lt_mul_of_pos_right gap
      ((A.lo_pos (z t)).trans_le (A.valid (z t)))]
  · intro x y g t
    obtain ⟨i,h,⟨l,r⟩,e⟩ := g.2 t
    obtain ⟨k,s,⟨d,p⟩,c⟩ := g.1
    refine ⟨i,⟨h.mem,h.left,h.right,h.ne⟩,?_⟩
    intro b₀ hb
    obtain ⟨v,u⟩ := a.far h.mem hj rfl ((A.lo_pos _).trans_le l)
      (lt_of_not_ge (of_decide_eq_false e)) ((reserved t).trans l) b₀ (h.mem_of hb)
    have early := a.outer s.mem hj rfl ((A.lo_pos _).trans_le d)
      (lt_of_not_ge (of_decide_eq_false c)) b₀ (s.mem_of hb)
    change ‖(S.inUnits (X₀ (g₀ j)) one_pos).Q i b₀‖ ∈ _
    rw [Set.mem_Icc,Sample.shift]
    refine ⟨a.travels h.mem s.mem _ (h.mem_of hb) (s.mem_of hb) ?_ ?_,?_⟩
    · linarith only [early,p,A.gaps (earlier t),mul_lt_mul_of_pos_right gap
        ((A.lo_pos t₀).trans_le (A.valid t₀)),A.lo_pos t₀,A.valid t₀]
    · linarith only [v,l]
    linarith only [u,r,a.expand (S.Q i b₀) (X₀ (g₀ j))]

/-- The nonmoving observations can all be tested in one translated
frame, with no change to the set of competitors. This form also
applies to the weighted tests on copies. -/
def Local (S : Sample R3 χ) (T : R3 → E) (w : Finset S.label → ℝ)
    (n : ℕ) (R : ℝ) (G : S.label → S.label → Prop) :=
  ∃ i ∈ S.M, ∃ x ∈ i, ∃ F, ∃ m : F ⊆ S.M,
    (∀ j ∈ F, ∀ y ∈ j, dist (T (S.Q j y)) (T (S.Q i x)) ≤ 201*w j) ∧
    ∃ C : Series ((S.inUnits (S.Q i x) one_pos).within F m) w n R,
      ∀ ⦃x y⦄, G x y → C.record x y

theorem widths (hj : j ∈ S.M) (gap : 4000*max 1 R < K) (z : Fin n → Fin b)
    (mono : StrictMono z) {G : S.label → S.label → Prop} (ne : ∃ x y, G x y)
    (sub₀ : ∀ ⦃x y⦄, G x y → ∀ t, observe S T w X₀ g₀ j A true (z t) x y) :
    Local S T w n R G := by
  let Y := S.inUnits (X₀ (g₀ j)) one_pos
  let U := S.M.filter fun i => ∀ l ∈ i, dist (T (S.Q i l)) (T (X₀ (g₀ j))) ≤ 201*w i
  have sub : U ⊆ Y.M := filter_subset _ _
  let part := fun t => S.M.filter fun i => A.lo (z t) ≤ 100*w i ∧ w i ≤ 40*A.hi (z t)
  obtain ⟨C,c⟩ := keep_series (S:=Y) (z:=w) (K:=R) sub part ne (by
    intro x y g t
    obtain ⟨i,h,⟨l,r⟩,e⟩ := sub₀ g t
    have d := of_decide_eq_true e
    have v := (A.lo_pos _).trans_le l
    have hi := (a.apart h.mem hj v).1.trans (mul_le_mul_of_nonneg_left r (by norm_num))
    exact ⟨i,mem_filter.mpr ⟨h.mem,l.trans d,hi⟩,
      mem_filter.mpr ⟨h.mem,a.near h.mem hj rfl v d⟩,h.mem,h.left,h.right,h.ne⟩)
    (by
      intro t u lt i hi m₀ k hk _
      have pi := mul_le_mul_of_nonneg_left (mem_filter.mp hi).2.2
        (by positivity : 0 ≤ max 1 R)
      have ag := mul_lt_mul_of_pos_right gap ((A.lo_pos (z t)).trans_le (A.valid (z t)))
      linarith only [pi,ag,A.gaps (mono lt),(mem_filter.mp hk).2.1,
        mul_le_mul_of_nonneg_right (le_max_right 1 R) (a.positive _ (sub m₀)).le])
  obtain ⟨x,hx,v⟩ := a.contact _ (a.groups.mem _ hj)
  refine ⟨_,a.groups.mem _ hj,x,hx,U,sub,?_⟩
  rw [← v]
  exact ⟨fun _ m => (mem_filter.mp m).2,C,c⟩

end Places

end
end Voronoi.Transverse
