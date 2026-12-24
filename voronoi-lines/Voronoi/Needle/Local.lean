import Voronoi.Needle.Data
import Voronoi.ContactOrder.Both
import Voronoi.Travel.Count

/-!
# Uniform prices at a common band or a common travel length
-/

namespace Voronoi.Needle

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Powers Tickets
variable {R₀ : Trio (Finset S.label) S.label}

/-- Each unordered support pair has at least one of the three
ordered occurrences. -/
theorem Roles.support_le (w : Roles S a n K R₀) (j : I ⊆ S.M) :
    (support I).card ≤ R₀.width I := by
  let sorted (e : S.label × S.label) := if e.1 < e.2 then e else e.swap
  let E (r) := I.image (sorted ∘ R₀.pair r)
  have incl : support I ⊆ (E none ∪ E (some false)) ∪ E (some true) := by
    intro e m
    obtain ⟨i,h,b⟩ := mem_biUnion.mp m
    obtain ⟨u,v,c⟩ := mem_two.mp b
    rw [← w.triple i (j h)] at u v
    obtain ⟨r,z⟩ := R₀.pairs i u v c.ne
    have same : sorted (R₀.pair r i) = e := by
      rcases z with z|z
      · simp [sorted,z,c]
      simp [sorted,z,not_lt.mpr c.le]
    have g : e ∈ E r := mem_image.mpr ⟨i,h,same⟩
    simp only [mem_union]
    rcases r with _|(_|_)
    · exact .inl (.inl g)
    · exact .inl (.inr g)
    exact .inr g
  have v (r) : (E r).card ≤ (I.image (R₀.pair r)).card :=
    Knows.card (fun _ _ _ _ h => congrArg sorted h)
  have b := (card_le_card incl).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_union_le ..) le_rfl))
  have h := b.trans (Nat.add_le_add (Nat.add_le_add (v none) (v (some false))) (v (some true)))
  unfold Trio.width
  simp only [Trio.pair,Option.elim] at h
  convert h using 1
  congr 3 <;> congr 2 <;> apply Subsingleton.elim

theorem single_at (j₀ : ℕ) : ∃ f : ℕ → ℕ, Agreement.Bound j₀ f ∧
    ∀ {S : Sample R3 χ} {a n K R}, Roles S a n K R →
      R.Local S.M (Guard.band S) (f (levels S.n)) := by
  obtain ⟨f,s,y⟩ := OneBand.marks χ j₀
  refine ⟨f,s,?_⟩
  intro S a n K R v I j same
  rcases I.eq_empty_or_nonempty with z|⟨i,m⟩
  · simp [z]
  have p : 0 < (2:ℝ)^(Guard.band S i) := by positivity
  have u : ContactOrder.band ((S.within I j).scaled p) := by
    intro k b
    have w := Dyadic.band (S.positive_r _ (j b)) (same k b i m)
    rw [Sample.scaled_r]
    exact ⟨(one_le_div p).mpr w.1,(div_le_iff₀ p).mpr w.2⟩
  exact (y _ u).trans (Nat.mul_le_mul_right _ (v.support_le j))

theorem single : ∃ f : ℕ → ℕ, Repetition.Small f ∧
    ∀ {S : Sample R3 χ} {a n K R}, Roles S a n K R →
      R.Local S.M (Guard.band S) (f (levels S.n)) := by
  obtain ⟨f,s,y⟩ := single_at (χ:=χ) 1
  exact ⟨f,s.small,y⟩

theorem travel_at (j₀ : ℕ) (pk : 1 ≤ M) :
    ∃ f : ℕ → ℕ, Agreement.Bound j₀ f ∧ ∀ {S : Sample R3 χ} {a t n K R},
      Roles S a n K R → Measurements S a t →
      ∀ I, I ⊆ S.M → ∀ T : ℝ, (∀ i ∈ I, S.d i ≤ M*T ∧ T ≤ t i) →
        I.card ≤ R.width I * f (levels S.n) := by
  obtain ⟨f,b,h⟩ := Travel.bound_at j₀ pk
  refine ⟨f,b,?_⟩
  intro S a t n K R v g I j T u
  rcases I.eq_empty_or_nonempty with z|⟨i,m⟩
  · simp [z]
  have p : 0 < T := pos_of_mul_pos_right ((S.positive_d _ (j m)).trans_le
    (u i m).1) (zero_le_one.trans pk)
  have z : (Travel.between M).applies (S.within I j) := by
    refine ⟨S.d,fun i => a i*S.d i,?_,T,p,?_⟩
    · intro l b
      obtain ⟨⟨x,h,y,t,w⟩,s⟩ := g.band l (j b)
      rw [one_mul] at w
      exact ⟨rfl,⟨x,h,y,t,w⟩,s⟩
    intro l b
    refine ⟨(u l b).1,?_⟩
    have d := S.positive_d _ (j b)
    have e := mul_le_mul_of_nonneg_right (u l b).2 (g.pa _ (j b)).le
    rw [← g.size l (j b)] at e
    rw [← mul_assoc,pow_two]
    exact mul_le_mul_of_nonneg_right e d.le
  exact (h _ z).trans (Nat.mul_le_mul_right _ (v.support_le j))

theorem travel (pk : 1 ≤ M) :
    ∃ f : ℕ → ℕ, Repetition.Small f ∧ ∀ {S : Sample R3 χ} {a t n K R},
      Roles S a n K R → Measurements S a t →
      ∀ I, I ⊆ S.M → ∀ T : ℝ, (∀ i ∈ I, S.d i ≤ M*T ∧ T ≤ t i) →
        I.card ≤ R.width I * f (levels S.n) := by
  obtain ⟨f,s,y⟩ := travel_at (χ:=χ) 1 pk
  exact ⟨f,s.small,y⟩

end
end Voronoi.Needle
