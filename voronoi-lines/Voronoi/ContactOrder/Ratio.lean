import Voronoi.ContactOrder.Band

/-!
# Combining all bands when incident chords have bounded ratios
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {d₀ : ℕ}
variable {S : Sample R3 (some d₀)} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r δ η : ℝ}
open Endpoint Timeline
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}

def ratio (P : ListData S b K) (H : Finset (Edge S)) (R : ℝ) :=
  ∀ a, ∀ e ∈ H, ∀ w ∈ H, side a e = side a w → P.D e ≤ R*P.D w

theorem ratio.sub (p : ratio P H R) (s : F ⊆ H) : ratio P F R :=
  fun a _ h _ g => p a _ (s h) _ (s g)

def cycleIndex (k : ℕ) (i : ℤ) : Fin (k+1) :=
  ⟨(i % (k+1 : ℤ)).toNat,by
    have := Int.emod_lt_of_pos i (show (0:ℤ) < k+1 by omega)
    omega⟩

theorem occurs {α β : Type} {E : Finset (α × α)} {f : α × α → β} {a : Bool}
    {x : α} {i : β} (h : i ∈ values E f a x) : ∃ e ∈ E, side a e = x ∧ f e = i := by
  obtain ⟨e,g,rfl⟩ := mem_image.mp h
  exact ⟨e,(mem_filter.mp g).1,(mem_filter.mp g).2,rfl⟩

theorem ratio.size (q : ratio P H R) (u : P.Valid H L) (big : R ≤ 2^k)
    (a : Bool) (x : Vertex S) : (values H (Dyadic.idx ∘ P.D) a x).card ≤ k+1 := by
  let V := values H (Dyadic.idx ∘ P.D) a x
  have inj : Set.InjOn (cycleIndex k) (V : Set ℤ) := by
    intro i hi j hj eq
    obtain ⟨e,l,c,rfl⟩ := occurs (show i ∈ V from hi)
    obtain ⟨w,r,d,rfl⟩ := occurs (show j ∈ V from hj)
    have f : Dyadic.color k (P.D e) = Dyadic.color k (P.D w) := eq
    rcases lt_trichotomy (Dyadic.idx (P.D e)) (Dyadic.idx (P.D w)) with t|t|t
    · exact ((Dyadic.gap big (u.positive l) (u.positive r) f t).not_ge
        (q a _ r _ l (d.trans c.symm))).elim
    · exact t
    · exact ((Dyadic.gap big (u.positive r) (u.positive l) f.symm t).not_ge
        (q a _ l _ r (c.trans d.symm))).elim
  exact (card_image_of_injOn inj).symm.le.trans ((card_le_univ _).trans_eq (Fintype.card_fin _))

theorem ratio.combine (p : ratio P H R) (u : P.Valid H L) (big : R ≤ 2^k)
    (pay : ∀ F ⊆ H, single P F → Cheap F C) : Cheap H (C*(2*(k+1))) := by
  refine by_code (Dyadic.idx ∘ P.D) (p.size u big) ?_
  rintro F s ⟨e,m⟩ t
  let d := (2:ℝ)^Dyadic.idx (P.D e)
  refine pay F s ⟨d/4,by unfold d; positivity,?_⟩
  intro w h
  have v : P.D w ∈ Set.Icc d (2*d) := Dyadic.band (u.positive (s h)) (t w h e m)
  constructor <;> linarith only [v.1,v.2]

theorem local_test (g : SingleTest d₀) :
    ∃ (m : ℕ) (R σ : ℝ), 0 < m ∧ 1 ≤ R ∧ 0 < σ ∧ ∀ M : ℝ, ∃ C : ℕ,
    ∀ {S : Sample R3 (some d₀)} {b L : ℕ} {K η : ℝ} {H : Finset (Edge S)} {P : ListData S b K},
      m ≤ b → R ≤ K → η ≤ σ → Far P H L η → roles H → ratio P H M → Cheap H (L*C) := by
  obtain ⟨m,C,R,σ,p,r,s,t⟩ := g
  refine ⟨m,R,σ,p,r,s,?_⟩
  intro M
  obtain ⟨k,g⟩ := pow_unbounded_of_one_lt M (by norm_num : (1:ℝ) < 2)
  refine ⟨C*(2*(k+1)),?_⟩
  intro S b L K η H P n d c u h y
  rw [← mul_assoc L]
  exact y.combine u.toValid g.le fun F sub => t n d c (u.sub sub) (h.sub sub)

end
end Voronoi.ContactOrder
