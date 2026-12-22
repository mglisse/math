import Voronoi.Plateaus.Count
import Voronoi.FixedWidth.Count

/-!
# Grouping the remaining marks separately inside each width range
-/

namespace Voronoi.Plateaus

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
open Paths

variable {h W₀ : Finset S.label → ℝ} {x' y' : S.label}
variable {F₀ : Finset (Finset S.label)}
variable {r : Finset S.label → ℕ}

structure Roots (S : Sample R3 χ) (c ε η J δ : ℝ) (a t h : Finset S.label → ℝ) : Prop
    extends Data S c ε η J δ a t h where
  sep : ∀ i ∈ S.M, ∀ j ∈ S.M, Guard.band S i = Guard.band S j →
    h i < h j → ∀ x ∈ i, x ∈ j →
      J*S.d i ≤ ‖S.Q i x-S.Q j x‖ ∨ J*(t i/2) ≤ S.r i*‖normal S i x-normal S j x‖

def Same (S : Sample R3 χ) (δ : ℝ) (h : Finset S.label → ℝ) (k i j : Finset S.label) :=
  h j = h k ∧ Link S 2 δ (FixedWidth.travel (h k) δ ∘ S.d) k i j

theorem same (g : Reach (Same S δ h) k n i) : h i = h k := by
  cases g with
  | start => rfl
  | step _ e => exact e.1

def slice (S : Sample R3 χ) (h : Finset S.label → ℝ) (H : ℝ) :=
  S.within (S.M.filter fun i => h i = H) (filter_subset _ _)

theorem restrict (g : Reach (Same S δ h) k n i) (e : h k = H) :
    Reach (Link (slice S h H) 2 δ (FixedWidth.travel H δ ∘ S.d)) k n i := by
  induction g with
  | start => exact .start _
  | @step n i j g v ih =>
    obtain ⟨eq,r⟩ := v
    rw [e] at r
    exact .step ih ⟨mem_filter.mpr ⟨r.first,(same g).trans e⟩,
      mem_filter.mpr ⟨r.last,eq.trans e⟩,r.band,r.small,r.along⟩

structure Second (S : Sample R3 χ) (c ε η J δ : ℝ) (a t h : Finset S.label → ℝ)
    (I : Finset (Finset S.label)) (root : Finset S.label → Finset S.label) (n : ℕ) : Prop
    extends Roots S c ε η J δ a t h where
  inside : I ⊆ S.M
  cost : 2*(n*δ) ≤ η
  path : ∀ i ∈ I, root i ∈ S.M ∧ Reach (Same S δ h) (root i) n i
  outside : ∀ i ∈ I, ∀ j ∈ I, S.d (root j) < S.d (root i) →
    ¬ Same S δ h (root i) i j

namespace Second
variable (p : Second S c ε η J δ a t h I root n)
include p

theorem report (pos : 0 < H) :
    FixedWidth.Report (slice S h H) c ε η J H δ a t (I.filter fun i => h i = H) root n := by
  have b : (slice S h H).M ⊆ S.M := filter_subset _ _
  have f (i) (m : i ∈ (slice S h H).M) : h i = H := (mem_filter.mp m).2
  have q := p.toData.sub b
  refine ⟨⟨q.toGroup,p.setup,p.choice,pos,?_,p.pd,p.low,q.length⟩,?_,p.cost,?_,?_⟩
  · intro i mi
    rw [← f _ mi]
    exact p.width _ (b mi)
  · intro i m
    obtain ⟨l,u⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨p.inside l,u⟩
  · intro i m
    obtain ⟨l,u⟩ := mem_filter.mp m
    obtain ⟨v,g⟩ := p.path _ l
    have e := (same g).symm.trans u
    exact ⟨mem_filter.mpr ⟨v,e⟩,restrict g e⟩
  intro i mi j mj lt r
  obtain ⟨l,u⟩ := mem_filter.mp mi
  obtain ⟨v,y⟩ := mem_filter.mp mj
  have z := (same (p.path _ l).2).symm.trans u
  apply p.outside _ l _ v lt
  refine ⟨y.trans z.symm,?_⟩
  rw [z]
  exact ⟨b r.first,b r.last,r.band,r.small,r.along⟩

omit p in
theorem singleton (m : i ∈ I) :
    i ∈ I.filter fun j => h j = h i := mem_filter.mpr ⟨m,rfl⟩

theorem below (m : i ∈ I) : S.d i ≤ FixedWidth.report S δ root i :=
  (p.report (p.pos _ (p.inside m))).below (singleton (h:=h) m)

theorem big (mi : i ∈ I) (mj : j ∈ I) (d : h i < h j) :
    4*FixedWidth.report S δ root i ≤ S.d j := by
  have u : FixedWidth.report S δ root i ≤ S.d (root i) :=
    (p.report (p.pos _ (p.inside mi))).upper (singleton (h:=h) mi)
  have f := (p.path _ mi).1
  have g := p.inside mj
  rw [same (p.path _ mi).2] at d
  linarith only [u,p.tiny f g (p.rise _ f _ g d).1,S.positive_d _ f,
    mul_le_mul_of_nonneg_right (p.low.trans p.setup.hc) (S.positive_d _ g).le]

theorem flat (g : FixedWidth.Tagging (χ:=χ) c ε J m) (b : F₀ ⊆ I)
    (uniform : ∀ i ∈ F₀, ∀ j ∈ F₀, i = root i ↔ j = root j) :
    Flats (S.within F₀ (b.trans p.inside)) c ε η J h (FixedWidth.report S δ root) m := by
  intro H pos U l eq
  have r : U ⊆ I.filter fun i => h i = H :=
    fun _ e => mem_filter.mpr ⟨b (l e),eq _ e⟩
  exact (p.report pos).prescribed g U r (fun _ x _ y => uniform _ (l x) _ (l y))

end Second

theorem second (p : Roots S c ε η J (unitCost η (levels S.n)) a t h) :
    ∃ I root, S.M.card ≤ 2*I.card ∧
      Second S c ε η J (unitCost η (levels S.n)) a t h I root (levels S.n) := by
  obtain ⟨I,r,b,w,path,out⟩ := grow (Same S (unitCost η (levels S.n)) h) S.d
    (S.size.trans_lt (levels_large _))
  refine ⟨I,r,w,p,b,?_,path,out⟩
  have l : 0 < (levels S.n : ℝ) := by exact_mod_cast levels_pos _
  unfold unitCost
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_pos l p.setup.ph]

end
end Voronoi.Plateaus
