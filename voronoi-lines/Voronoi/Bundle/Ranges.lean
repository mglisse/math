import Voronoi.Bundle.Caps
import Voronoi.Exponent.Dyadic

/-!
# Charging the angular ranges to the pairs that occur in them
-/

namespace Voronoi.Bundle

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N T X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {f : ℕ → ℕ} {w : Finset S.label → ℝ}

/-- A mark-wise condition which may use one number per ordered pair.
Only the gap bounds are needed when charging the cones to pairs. -/
structure FamilyTag (τ : ℝ) where
  test : ∀ {α : Type}, (α → α → ℝ) → (α → Site R3) → Finset α → R3 → ℝ → ℝ → Prop
  pos : ∀ {α : Type} {price : α → α → ℝ} {L : α → Site R3} {i X s d}, test price L i X s d → 0 < s
  angle : ∀ {α : Type} {price : α → α → ℝ} {L : α → Site R3} {i X s d}, test price L i X s d →
    ∀ x ∈ i, ∀ y ∈ i, x ≠ y → gap (L x).u (L y).u ∈ Set.Icc (τ*s) s

namespace FamilyTag
variable {κ : ℝ} {H : FamilyTag τ}

def InPatch (H : FamilyTag τ) (κ : ℝ) (S : Sample R3 χ) :=
  ∃ price : S.label → S.label → ℝ,
  ∃ a : ℝ, 0 < a ∧ a ≤ κ ∧ ∃ N : R3, ‖N‖ = 1 ∧
  ∀ i ∈ S.M, (∀ x ∈ i, gap (S.L x).u N ≤ 4*a) ∧
    ∃ s, s ∈ Set.Icc a (2*a) ∧ H.test price S.L i (S.X i) s (S.d i)

def InRange (H : FamilyTag τ) (κ : ℝ) (S : Sample R3 χ) :=
  ∃ price : S.label → S.label → ℝ,
  ∃ a : ℝ, 0 < a ∧ a ≤ κ ∧
    ∀ i ∈ S.M, ∃ s, s ∈ Set.Icc a (2*a) ∧ H.test price S.L i (S.X i) s (S.d i)

theorem by_caps (t : Guard.Bound (χ:=χ) (InPatch H κ)) : Guard.Bound (χ:=χ) (InRange H κ) := by
  obtain ⟨D,pack⟩ := Spatial.packing R3 4
  refine parts t (4*D) ?_
  rintro S ⟨price,a,p,l,u⟩
  obtain ⟨r,v⟩ := S.choose_role 0
  letI : DecidableEq R3 := Classical.typeDecidableEq _
  let V := fun x => (S.L x).u
  obtain ⟨T,z,sub,step,f⟩ := patch_cover p (univ.image V)
  let N := fun i => z (V (r i))
  have g (i) : N i ∈ T ∧ dist (V (r i)) (N i) ≤ a :=
    f _ (mem_image_of_mem V (mem_univ _))
  have near (i) (m : i ∈ S.M) (x) (hx : x ∈ i) : gap (S.L x).u (N i) ≤ 4*a := by
    rcases eq_or_ne x (r i) with e|e
    · subst x
      exact (min_le_left _ _).trans ((g i).2.trans (by linarith only [p]))
    obtain ⟨s,b,w⟩ := u i m
    refine (gap_triangle _ (V (r i)) _).trans (add_le_add
      ((H.angle w _ hx _ (v _ m).1 e).2.trans b.2) (g i).2 |>.trans ?_)
    linarith only [p]
  refine ⟨R3,N,?_,?_⟩
  · intro e _
    refine (card_le_card ?_).trans (near_caps p pack step (V e.1))
    intro Z b
    obtain ⟨i,m,rfl⟩ := mem_image.mp b
    obtain ⟨h,c⟩ := mem_occurrences.mp m
    exact mem_filter.mpr ⟨(g i).1,near i h _ (mem_two.mp c).1⟩
  intro i _
  have norm : ‖N i‖ = 1 := by
    obtain ⟨x,_,e⟩ := mem_image.mp (sub (g i).1)
    rw [← e]
    exact (S.L x).unit
  refine ⟨price,a,p,l,N i,norm,?_⟩
  intro j m
  obtain ⟨h,e⟩ := mem_fiber.mp m
  exact ⟨e ▸ near j h,u j h⟩

def SmallAngles (H : FamilyTag τ) (κ : ℝ) (S : Sample R3 χ) :=
  ∃ price : S.label → S.label → ℝ,
  ∀ i ∈ S.M, ∃ s, s ≤ κ ∧ H.test price S.L i (S.X i) s (S.d i)

theorem by_range (p : 0 < τ) (t : Guard.Bound (χ:=χ) (InRange H κ)) :
    Guard.Bound (χ:=χ) (SmallAngles H κ) := by
  obtain ⟨J,g⟩ := pow_unbounded_of_one_lt τ⁻¹ (by norm_num : (1:ℝ) < 2)
  refine parts t (J+1) ?_
  rintro S ⟨price,h⟩
  choose! s cap w using h
  let z := Dyadic.idx ∘ s
  refine ⟨ℤ,z,?_,?_⟩
  · intro e _
    letI : DecidableEq ℤ := Classical.typeDecidableEq _
    let B := (occurrences S.M e).image z
    have rep (u : ℤ) (m : u ∈ B) : ∃ i ∈ occurrences S.M e, z i = u := mem_image.mp m
    choose! i m eq using rep
    have band (u) (l : u ∈ B) :
        0 < s (i u) ∧ gap (S.L e.1).u (S.L e.2).u ∈ Set.Icc (τ*s (i u)) (s (i u)) := by
      obtain ⟨a,b⟩ := mem_occurrences.mp (m u l)
      obtain ⟨hx,hy,xy⟩ := mem_two.mp b
      exact ⟨H.pos (w _ a),H.angle (w _ a) _ hx _ hy xy.ne⟩
    let f := fun u => Dyadic.color J (s (i u))
    have step {u v} (a : u ∈ B) (b : v ∈ B) (e : f u = f v) : v ≤ u := by
      by_contra! r
      have l : z (i u) < z (i v) := by rwa [eq u a,eq v b]
      have k := Dyadic.gap g.le (band u a).1 (band v b).1 e l
      rw [inv_mul_lt_iff₀ p] at k
      exact k.not_ge ((band v b).2.1.trans (band u a).2.2)
    have inj : Set.InjOn f (B : Set ℤ) :=
      fun _ a _ b e => le_antisymm (step b a e.symm) (step a b e)
    change B.card ≤ J+1
    rw [← card_image_of_injOn inj]
    exact (card_le_univ _).trans (by simp)
  intro i m
  refine ⟨price,2^z i,by positivity,(Dyadic.lower (H.pos (w i m))).trans (cap i m),?_⟩
  intro j u
  obtain ⟨l,e⟩ := mem_fiber.mp u
  exact ⟨s j,Dyadic.band (H.pos (w j l)) e,w j l⟩

def Good (H : FamilyTag τ) (S : Sample R3 χ) :=
  ∃ price : S.label → S.label → ℝ,
  ∀ i ∈ S.M, ∃ s, H.test price S.L i (S.X i) s (S.d i)

theorem large (p : 0 < τ) (l : 0 < κ) (m : i ∈ S.M)
    {price : S.label → S.label → ℝ} (t : H.test price S.L i (S.X i) s (S.d i)) (u : κ ≤ s) :
    Nearby.Turn S i (4 / ((τ*κ)^2/2)) := by
  obtain ⟨x,y,e,_⟩ := achieved m
  have a := (mul_le_mul_of_nonneg_left u p.le).trans (H.angle t _ e.left _ e.right e.ne).1
  have b := pow_le_pow_left₀ (by positivity) a 2
  rw [gap_sq (S.L x).unit (S.L y).unit] at b
  exact ⟨x,e.left,y,e.right,across (by positivity) (S.L x).unit (S.L y).unit (by linarith only [b])⟩

theorem count (V : Motion χ) (P : Angles χ) (p : 0 < τ) (l : 0 < κ)
    (t : Guard.Bound (χ:=χ) (InPatch H κ)) : Guard.Bound (χ:=χ) (Good H) := by
  have small := by_range p (by_caps t)
  refine small.split (Guard.turning V P (by positivity : 0 < 4/((τ*κ)^2/2))) ?_
  rintro S ⟨price,h⟩
  choose! s f using h
  let z := fun i => decide (s i ≤ κ)
  refine ⟨z,?_⟩
  intro i _
  by_cases e : z i = true
  · refine .inl ⟨price,?_⟩
    intro j m
    obtain ⟨g,b⟩ := mem_fiber.mp m
    exact ⟨s j,of_decide_eq_true (b.trans e),f j g⟩
  refine .inr ?_
  intro j m
  obtain ⟨g,b⟩ := mem_fiber.mp m
  exact large p l m (f j g) (le_of_not_ge fun r => e (b.symm.trans (decide_eq_true r)))

end FamilyTag

/-- A mark-wise condition supplying a positive angular scale.
Only the gap bounds are needed when charging the cones to pairs. -/
structure ScaleTag (τ : ℝ) where
  test : ∀ {α : Type}, (α → Site R3) → Finset α → R3 → ℝ → ℝ → Prop
  pos : ∀ {α : Type} {L : α → Site R3} {i X s d}, test L i X s d → 0 < s
  angle : ∀ {α : Type} {L : α → Site R3} {i X s d}, test L i X s d →
    ∀ x ∈ i, ∀ y ∈ i, x ≠ y → gap (L x).u (L y).u ∈ Set.Icc (τ*s) s

namespace ScaleTag

variable {κ : ℝ} {H : ScaleTag τ}

def InPatch (H : ScaleTag τ) (κ : ℝ) (S : Sample R3 χ) :=
  ∃ a : ℝ, 0 < a ∧ a ≤ κ ∧ ∃ N : R3, ‖N‖ = 1 ∧
  ∀ i ∈ S.M, (∀ x ∈ i, gap (S.L x).u N ≤ 4*a) ∧
    ∃ s, s ∈ Set.Icc a (2*a) ∧ H.test S.L i (S.X i) s (S.d i)

def Good (H : ScaleTag τ) (S : Sample R3 χ) :=
  ∀ i ∈ S.M, ∃ s, H.test S.L i (S.X i) s (S.d i)

def lift (H : ScaleTag τ) : FamilyTag τ where
  test _ := H.test
  pos p := H.pos p
  angle p := H.angle p

theorem count (V : Motion χ) (P : Angles χ) (p : 0 < τ) (l : 0 < κ)
    (t : Guard.Bound (χ:=χ) (InPatch H κ)) : Guard.Bound (χ:=χ) (Good H) := by
  obtain ⟨f,s,d⟩ := t
  have g : Guard.Bound (χ:=χ) (H.lift.InPatch κ) := ⟨f,s,by rintro S ⟨_,h⟩; exact d S h⟩
  obtain ⟨j,r,h⟩ := FamilyTag.count V P p l g
  exact ⟨j,r,fun S z => h S ⟨fun _ _ => 0,z⟩⟩

end ScaleTag

end
end Voronoi.Bundle

