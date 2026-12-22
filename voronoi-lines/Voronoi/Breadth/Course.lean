import Voronoi.Breadth.Order

/-!
# The order information retained under translation and restriction
-/

namespace Voronoi.Breadth

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}

abbrev Value (S : Sample R3 χ) := Finset S.label → S.label → ℝ

def Common (S : Sample R3 χ) (c : ℝ) :=
  ∀ i ∈ S.M, ∀ x ∈ i, ∀ j ∈ S.M, ∀ y ∈ j, ‖normal S i x-normal S j y‖ ≤ c

def BandGap (J : ℝ) (S : Sample R3 χ) :=
  ∀ i ∈ S.M, ∀ j ∈ S.M, Guard.band S i < Guard.band S j → J*S.r i ≤ S.r j

/-- Both the ordinary and the stretched metric are translation invariant.
The measuring map takes values in the same fixed product space in both cases. -/
abbrev Scale := R3 → R3 × R3

def Invariant (φ : Scale) :=
  ∀ X Y Z : R3, dist (φ (X-Z)) (φ (Y-Z)) = dist (φ X) (φ Y)

theorem Invariant.zero {φ : Scale} (v : Invariant φ) (X Y : R3) :
    dist (φ (X-Y)) (φ 0) = dist (φ X) (φ Y) := by
  simpa only [sub_self] using v X Y Y

theorem gauge_shift {φ : Scale} (g : Gauge S φ S.d) (v : Invariant φ) (O : R3) :
    Gauge (S.inUnits O one_pos) φ (S.inUnits O one_pos).d := by
  refine ⟨(S.inUnits O one_pos).positive_d,g.expand,?_,?_⟩
  · intro i a j b x l h
    rw [Bundle.translated_foot,Bundle.translated_foot,v _ _ _,dist_sub_right]
    exact g.along _ a _ b _ l h
  intro i a x l y h
  rw [Bundle.translated_foot,Bundle.translated_foot,v _ _ _]
  exact (g.spread _ a _ l _ h).trans (div_one (S.d i)).symm.le

/-- All information about the auxiliary spheres has been condensed
to a color and a scalar at each contact. -/
structure Course (S : Sample R3 χ) (c ε η J : ℝ) (w : Finset S.label → ℝ)
    (tag : Keys S n) (val : Value S) (φ : Scale) : Prop where
  metric : Gauge S φ S.d
  invariant : Invariant φ
  setup : Setup c ε η J
  aligned : Aligned S c
  cap : Common S c
  bands : BandGap J S
  lower : ∀ i ∈ S.M, S.d i ≤ w i
  kind : ∀ i ∈ S.M, S.d i = w i ∨ S.d i ≤ η*w i
  turn : ∀ i ∈ S.M, ∀ x ∈ i, ∀ j ∈ S.M, ∀ y ∈ j,
    tag i x = tag j y →
    dist (φ (S.Q j y)) (φ (S.Q i x)) ≤ 2*ε*w i →
    dist (φ (S.Q i x)) (φ (S.Q j y)) ≤ 2*ε*w j →
    J*S.r i ≤ S.r j ∨ 16384*w i < η*w j →
    Turns c (w i) (S.r i) (S.r j) (normal S i x) (normal S j y) (val i x) (val j y)

namespace Course
variable {tag : Keys S n} {val : Value S} {φ : Scale} (d₀ : Course S c ε η J w tag val φ)
include d₀

theorem pos (mi : i ∈ S.M) : 0 < w i := (S.positive_d _ mi).trans_le (d₀.lower _ mi)

theorem small (i : Finset S.label) (x : S.label) :
    ‖S.Q i x‖ ≤ dist (φ (S.Q i x)) (φ 0) := by
  simpa only [dist_zero_right] using d₀.metric.expand (S.Q i x) 0

theorem sub (b : I ⊆ S.M) : Course (S.within I b) c ε η J w tag val φ :=
  ⟨d₀.metric.sub b,d₀.invariant,d₀.setup,fun _ m _ h _ l _ v => d₀.aligned _ (b m) _ h _ (b l) _ v,
    fun _ m _ h _ l _ v => d₀.cap _ (b m) _ h _ (b l) _ v,
    fun _ m _ l => d₀.bands _ (b m) _ (b l),
    fun _ m => d₀.lower _ (b m),fun _ m => d₀.kind _ (b m),
    fun _ m _ h _ l _ v => d₀.turn _ (b m) _ h _ (b l) _ v⟩

theorem shift (O : R3) : Course (S.inUnits O one_pos) c ε η J w tag val φ := by
  let T := S.inUnits O one_pos
  have r (i) : T.r i = S.r i := div_one _
  have s (i) : T.d i = S.d i := div_one _
  have g (i) : Guard.band T i = Guard.band S i := congrArg Dyadic.idx (r i)
  change Course T c ε η J w tag val φ
  refine ⟨gauge_shift d₀.metric d₀.invariant O,d₀.invariant,d₀.setup,d₀.aligned,?_,?_,?_,?_,?_⟩
  · intro i m x p j l y v
    rw [Guard.normal_shift,Guard.normal_shift]
    exact d₀.cap _ m _ p _ l _ v
  · intro i m j l
    rw [r,r,g,g]
    exact d₀.bands _ m _ l
  · intro i m
    rw [s]
    exact d₀.lower _ m
  · intro i m
    rw [s]
    exact d₀.kind _ m
  intro i m x p j l y v
  rw [r,r,Guard.normal_shift,Guard.normal_shift,Bundle.translated_foot,Bundle.translated_foot,
    d₀.invariant _ _ _,d₀.invariant _ _ _]
  exact d₀.turn _ m _ p _ l _ v

end Course

def Track (S : Sample R3 χ) (c ε η J : ℝ) (n : ℕ) :=
  ∃ w, ∃ tag : Keys S n, ∃ val φ, Course S c ε η J w tag val φ

structure Start (c J : ℝ) (S : Sample R3 χ) : Prop where
  aligned : Aligned S c
  cap : Common S c
  bands : BandGap J S
  slim : ∀ i ∈ S.M, S.d i ≤ c*S.r i
  across : Far S c

end
end Voronoi.Breadth

