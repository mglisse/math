import Voronoi.Paths.Assign
import Voronoi.Scales.Trials
import Voronoi.Scales.Pinned

/-!
# The comparisons that survive the removal of auxiliary spheres
-/

namespace Voronoi.Paths

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}
variable {tag : Keys S n} {axis : Fin n → R3}
variable {C₀ : Finset (Finset S.label × S.label)} {p₀ p₁ p₂ : Finset S.label × S.label}
variable {root : Finset S.label → Finset S.label}

/-- A direct comparison can use the color of both pinned contacts. In
particular, that color can record displacements from the shared line. -/
def Direct (S : Sample R3 χ) (c ε J : ℝ) (t w : Finset S.label → ℝ)
    (tag : Keys S n) (i : Finset S.label) (x : S.label) (V : R3) :=
  ∀ j ∈ S.M, ∀ y ∈ j, ∀ u ∈ i, u ∈ j → tag i x = tag j y →
    ‖S.Q j y-S.Q i x‖ ≤ 2*(ε/100000)*w i → Scales.Tests S J c t i x j y V

structure Plan (S : Sample R3 χ) (K c ε η J : ℝ) (a t w : Finset S.label → ℝ)
    (tag : Keys S n) (axis : Fin n → R3) : Prop
    extends Scales.Criteria S c ε η J t w where
  pk : 2 ≤ K
  small : K*c ≤ 1
  unit : ∀ k, ‖axis k‖ = 1
  pa : ∀ i ∈ S.M, 0 < a i
  kind : ∀ i ∈ S.M, S.d i = w i ∨ S.d i ≤ (η/100000)*w i
  scale : ∀ i ∈ S.M, ∀ j ∈ S.M, K*w i ≤ w j → Scales.Jump η (t i) (t j)
  apart : ∀ i ∈ S.M, ∀ j ∈ S.M, Guard.band S i = Guard.band S j →
    K*w i ≤ w j → ∀ x ∈ i, x ∈ j →
      J*w i ≤ ‖S.Q i x-S.Q j x‖ ∨ J*t i ≤ S.r i*‖normal S i x-normal S j x‖
  across : ∀ i ∈ S.M, ∀ j ∈ S.M, K*S.d i ≤ w j → w i ≤ w j → ∀ x ∈ i, ∀ y ∈ i,
    ‖Height.h (S.L x).u (S.Q i y-S.Q i x)‖ ≤ ε/100000*a j*w j
  respond : ∀ i ∈ S.M, ∀ x ∈ i,
    Answer S c ε J (a i) (t i) (w i) i x (axis (tag i x)) ∨
    Direct S c ε J t w tag i x (axis (tag i x))

def Planned (K c ε η J : ℝ) (n : ℕ) (S : Sample R3 χ) :=
  ∃ a t w, ∃ tag : Keys S n, ∃ axis, Plan S K c ε η J a t w tag axis

theorem Span.sub (h : Span S C₀ b d X Y) (f : I ⊆ S.M) :
    Span (S.within I f) C₀ b d X Y :=
  ⟨h.near,h.test⟩

theorem Answer.sub (h : Answer S c ε J b T D i x V) (f : I ⊆ S.M) :
    Answer (S.within I f) c ε J b T D i x V := by
  intro j mj y my u hu span
  have v : bridge S b (ε/100*D) i x j y u := ⟨span.near,span.test⟩
  exact h _ (f mj) _ my _ hu v

theorem Assignment.plan (s : Setup c ε η J) (small : K*c ≤ 1) :
    ∃ m, ∀ (S : Sample R3 χ) (a t : Finset S.label → ℝ) (δ : ℝ) (n : ℕ)
      (I : Finset (Finset S.label)) (root : Finset S.label → Finset S.label),
      Room S K c ε η J δ a t → ∀ h : Assignment S I root K η δ t n,
      Planned K c ε η J m (S.within I h.sub) := by
  obtain ⟨m,z,v,f⟩ := compass s.pos
  let dir := fun k => if ‖v k‖ = 1 then v k else EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have unit (k) : ‖dir k‖ = 1 := by
    unfold dir
    split
    · assumption
    simp
  refine ⟨m,?_⟩
  intro S a t δ n I root p h
  choose! U un ht using fun i (mi : i ∈ I) x hx =>
    p.responds (h.mem mi) (h.path _ mi).2 h.cost (x:=x) hx
  let tag : Keys S m := fun i x => z (U i x)
  refine ⟨a ∘ root,fun i => t (root i)/2,S.d ∘ root,tag,dir,⟨s,
    fun _ mi _ hx _ mj => p.dir _ (h.sub mi) _ hx _ (h.sub mj),
    fun _ mi _ hx _ mj => p.cap _ (h.sub mi) _ hx _ (h.sub mj),
    fun _ mi _ mj => p.bands _ (h.sub mi) _ (h.sub mj),
    fun _ mi => half_pos (p.pt _ (h.mem mi)),?_,fun _ mi => h.lower p.pk mi⟩,
    p.pk,small,unit,fun _ mi => p.pa _ (h.mem mi),fun _ mi => h.kind p mi,
    fun _ mi _ mj => p.jump (h.mem mi) (h.mem mj),?_,?_,?_⟩
  · intro i mi
    change 32000*S.d (root i) ≤ t (root i)/2
    rw [p.size _ (h.mem mi)]
    have b : 64000*a (root i) ≤ 1 := by linarith only [p.small _ (h.mem mi),s.tiny]
    linarith only [mul_le_mul_of_nonneg_left b (p.pt _ (h.mem mi)).le]
  · intro i mi j mj band gap x hx hy
    exact h.apart p mi mj band gap hx hy
  · intro i mi j mj gap _ x hx y hy
    refine (p.toMeasurements.across (h.sub mi) hx hy).trans ?_
    change a i*S.d i ≤ ε/100000*a (root j)*S.d (root j)
    have d := mul_pos (p.pa _ (h.mem mj)) (S.positive_d _ (h.mem mj))
    linarith only [(p.tiny (h.sub mi) (h.mem mj) gap).2,
      mul_le_mul_of_nonneg_right (p.smallCost.trans s.eh) d.le,mul_pos s.pe d]
  intro i mi x hx
  obtain ⟨d,l⟩ := f _ (un _ mi _ hx)
  left
  refine (ht i mi x hx (dir (tag i x)) ?_).sub h.sub
  simpa only [tag,dir,if_pos d] using l

end
end Voronoi.Paths
