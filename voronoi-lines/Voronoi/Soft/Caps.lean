import Voronoi.Soft.Face

/-!
# Separating large aspect ratios before choosing the directions
-/

namespace Voronoi.Soft

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
open ShortPairs
variable {w : Finset S.label → ℝ}
variable {D₀ : S.label → Prop}

def Patches (K η B : ℝ) (S : Sample R3 χ) := ∃ D₀ a t, Patch S D₀ a K η B ∧ Measurements S a t

def Narrow (K η κ B : ℝ) (S : Sample R3 χ) :=
  ∃ D₀ a t, Patch S D₀ a K η B ∧ Measurements S a t ∧ Aligned S κ ∧ Paths.Near S a ∧
    ∀ i ∈ S.M, 64*a i ≤ κ

structure Caps (K δ B κ : ℝ) : Prop where
  big : 1 ≤ K
  pos : 0 < κ
  small : 1000*κ ≤ 1
  trim : 20*B*κ ≤ 1/20
  slope : 402*κ ≤ δ*((1/20)/2)
  near : scale B*κ ≤ 1
  pb : 0 < B

namespace Caps
variable (p : Caps K δ B κ)
include p

omit p in
theorem limit (m : Measurements S a t) (l : i ∈ S.M) (v : 64*a i ≤ κ) :
    4*S.d i ≤ κ*S.r i := by
  have z := S.positive_r i l
  linarith only [m.short l,mul_le_mul_of_nonneg_right v z.le,mul_pos (m.pa _ l) z]

theorem narrow {Λ : (ℕ → ℕ) → Prop} [Costs Λ] (h : Guard.Bound (χ:=χ) (Charts K η δ B) Λ) :
    Guard.Bound (χ:=χ) (Narrow K η κ B) Λ := by
  obtain ⟨e,l,u,s⟩ := Breadth.Setup.make p.pos p.small
  refine Breadth.by_normals s (rays h) ?_ ?_
  · rintro S ⟨D₀,a,t,b,m,_,_,thin⟩ i r
    exact limit m r (thin _ r)
  rintro S ⟨D₀,a,t,b,m,g,r,thin⟩ I sub cap _
  refine ⟨D₀,a,t,b.sub sub,⟨m.sub sub,p.big,fun _ n => r _ (sub n),
    fun _ n _ x _ z _ y => (cap _ n _ x _ z _ y).trans s.cap⟩,⟨?_,?_,?_⟩,?_⟩
  · intro i n
    change 201*S.d i < S.r i
    have d := sub n
    linarith only [limit m d (thin _ d),mul_le_mul_of_nonneg_right p.small (S.positive_r i d).le,
      S.positive_r i d]
  · intro i x y v
    exact (mul_le_mul_of_nonneg_left (g i (sub v.mem) y v.right i (sub v.mem) x v.left)
      (mul_pos (by norm_num) p.pb).le).trans p.trim
  · intro i x y v
    exact (mul_le_mul_of_nonneg_left (g i (sub v.mem) y v.right i (sub v.mem) x v.left)
      (by norm_num)).trans p.slope
  intro i l
  have ps : 0 < scale B := by unfold scale; have := p.pb; positivity
  linarith only [mul_le_mul_of_nonneg_left (thin _ (sub l)) ps.le,p.near]

theorem patches {j₀ : ℕ} (V : Motion χ) (P : Angles χ)
    (pv : Agreement.Bound j₀ (V.price V.need)) (pz : Agreement.Bound j₀ P.labels) (h : Guard.Bound (χ:=χ) (Charts K η δ B) (Agreement.Bound j₀)) :
    Guard.Bound (χ:=χ) (Patches K η B) (Agreement.Bound j₀) := by
  let Q : Sample R3 χ → Prop := fun S => ∃ D₀ a t, Patch S D₀ a K η B ∧ Measurements S a t ∧
    ∀ i ∈ S.M, 64*a i ≤ κ
  have slim : Guard.Bound (χ:=χ) Q (Agreement.Bound j₀) := by
    refine Paths.by_direction (p.narrow h) p.pos (by linarith only [p.small]) ?_
    rintro S ⟨D₀,a,t,b,m,r⟩
    refine ⟨a,t,m,r,?_⟩
    intro I sub N _ _ z v
    exact ⟨D₀,a,t,(b.sub sub).face N,(m.sub sub).face N,z,v,fun _ l => r _ (sub l)⟩
  have hi := all_breadths_at V P pv pz (show 0 < κ/64 by have := p.pos; positivity)
  refine slim.split hi ?_
  rintro S ⟨D₀,a,t,b,m⟩
  let k := fun i => decide (64*a i ≤ κ)
  refine ⟨k,?_⟩
  intro i _
  have sub : (S.piece k i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  by_cases z : k i = true
  · exact .inl ⟨D₀,a,t,b.sub sub,m.sub sub,fun _ h =>
      of_decide_eq_true ((mem_fiber.mp h).2.trans z)⟩
  right
  intro j l
  have m₀ : ¬64*a j ≤ κ := fun x => z ((mem_fiber.mp l).2.symm.trans (decide_eq_true x))
  obtain ⟨x,r,y,q,d⟩ := (m.band _ (sub l)).1
  refine ⟨x,r,y,q,le_trans ?_ d⟩
  exact mul_le_mul_of_nonneg_right (by linarith only [m₀]) (S.positive_d _ (sub l)).le

end Caps

end
end Voronoi.Soft
