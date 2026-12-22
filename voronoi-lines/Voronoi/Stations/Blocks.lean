import Voronoi.Stations.Remote

/-!
# A distance threshold from one observation in each block
-/

namespace Voronoi.Stations

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {side : S.label → Prop} {A₀ : Fin n → S.label → S.label → Finset S.label}
variable {G : S.label → S.label → Prop}
variable {u₀ v₀ : Bool} {B : Data S.label}
variable {A₁ : Fin (m*(n+1)+1) → S.label → S.label → Finset S.label}
variable {H₁ : Fin m → ℝ}

def atStep (r : Fin m) (l : Fin n) : Fin (m*(n+1)+1) := Ribbon.index m n r l.succ

def Gaps (B : Data S.label) (F : S.label → S.label → Prop)
    (A₀ : Fin n → S.label → S.label → Finset S.label) :=
  ∀ ⦃r r'⦄, r < r' → ∀ ⦃x y z v⦄, F x y → F z v →
    2*B.size (A₀ r x y) ≤ B.size (A₀ r' z v)

/-- A reserved step needs room on both sides. Its pressure can be
arbitrarily large when the radii grow. -/
def reserve {α : Type} (B : Data α) (i : Finset α) := max (B.size i) (B.diam i)

def Strides (S : Sample R3 χ) (J : ℝ) (B : Data S.label) (F : S.label → S.label → Prop)
    (A₀ : Fin n → S.label → S.label → Finset S.label) :=
  ∀ ⦃r r'⦄, r < r' → ∀ ⦃x y z v⦄, F x y → F z v →
    10000000000000000*reserve B (A₀ r x y) ≤ B.diam (A₀ r' z v) ∧
    Earlier S J B (A₀ r x y) (A₀ r' z v)

theorem Plan.strides (p₀ : Plan S c ε η J B) (d₀ : Records S B ε s F A₀ u₀ v₀)
    (growth : Gaps (S:=S) B F A₀) : Strides S J B F A₀ := by
  intro r r' lt x y z v e h
  have a := (d₀.pin r e).hit.mem
  have b := (d₀.pin r' h).hit.mem
  have g := growth lt e h
  have j := p₀.jump _ a _ b g
  exact ⟨le_trans (mul_le_mul_of_nonneg_left
    ((max_le (p₀.fit _ a) (p₀.first _ a)).trans (p₀.last _ a)) (by norm_num)) j,
    .inl ⟨j,p₀.apart _ a _ b g⟩⟩

structure Blocks (S : Sample R3 χ) (B : Data S.label) (ε J s : ℝ)
    (F : S.label → S.label → Prop)
    (A₁ : Fin (m*(n+1)+1) → S.label → S.label → Finset S.label)
    (H₁ : Fin m → ℝ) (u₀ v₀ : Bool) : Prop extends Records S B ε s F A₁ u₀ v₀ where
  growth : Strides S J B F A₁
  lo : ∀ r, 1000*s ≤ H₁ r
  hi : ∀ r l ⦃x y⦄, F x y → 1000000*H₁ r ≤ B.diam (A₁ (atStep r l) x y)
  jump : ∀ ⦃r r'⦄, r < r' → ∀ l ⦃x y⦄, F x y → 100*B.diam (A₁ (atStep r l) x y) ≤ H₁ r'

theorem Records.blocks (d₀ : Records S B ε s F A₁ u₀ v₀) (p₀ : Board S c ε η J B)
    (growth : Strides S J B F A₁) (e : F x y) : ∃ H₁, Blocks (m:=m) (n:=n) S B ε J s F A₁ H₁ u₀ v₀ := by
  let ref := fun r => Ribbon.index m n r 0
  let cut := fun r => reserve B (A₁ (ref r) x y)
  have f (r) := d₀.pin (ref r) e
  have t (r) := (f r).hit.mem
  refine ⟨cut,d₀,growth,?_,?_,?_⟩
  · intro r
    have a₀ := mul_le_mul_of_nonneg_right (p₀.setup.ec.trans p₀.setup.cap) (p₀.ps (t r)).le
    unfold cut
    exact le_trans (by linarith only [(f r).small,a₀,p₀.ps (t r)]) (le_max_left _ _)
  · intro r l u v h
    have lt : ref r < atStep r l := Ribbon.same r (Fin.succ_pos l)
    have z := (growth lt e h).1
    unfold cut
    linarith only [z,p₀.ps (t r),show B.size (A₁ (ref r) x y) ≤ reserve B (A₁ (ref r) x y) from le_max_left _ _]
  intro r r' lt l u v h
  have w : atStep r l < ref r' := Ribbon.later lt _ _
  have j := (d₀.pin (atStep r l) h).hit.mem
  have z := (growth w h e).1
  unfold cut
  have lo : B.diam (A₁ (atStep r l) u v) ≤ reserve B (A₁ (atStep r l) u v) :=
    le_max_right _ _
  exact le_trans (by linarith only [z,p₀.pd j,lo]) (le_max_right _ _)

theorem Records.select (d₀ : Records S B ε s F A₀ u₀ v₀) (growth : Strides S J B F A₀)
    (sub : ∀ ⦃x y⦄, G x y → F x y) (r : Fin m → Fin n) (inc : StrictMono r)
    (tiny : ∀ l ⦃x y⦄, G x y → 1000000*s ≤ B.diam (A₀ (r l) x y)) :
    Rows S B ε J s G (A₀ ∘ r) u₀ v₀ := by
  obtain ⟨side,u⟩ := d₀.sides
  exact ⟨⟨⟨side,fun _ _ h => u (sub h)⟩,fun _ _ _ h => d₀.pin _ (sub h),
    fun _ _ _ h => d₀.first _ (sub h),fun _ _ _ h => d₀.last _ (sub h)⟩,
    tiny,fun _ _ lt _ _ _ _ h l => (growth (inc lt) (sub h) (sub l)).2⟩

namespace Blocks
variable (d₀ : Blocks (n:=n) S B ε J s F A₁ H₁ u₀ v₀)
include d₀

theorem le (r : Fin m) (e : F x y) : s ≤ H₁ r := by
  have p := d₀.pin (Ribbon.index m n r 0) e
  linarith only [p.near,norm_nonneg (S.Q (A₁ (Ribbon.index m n r 0) x y) x),d₀.lo r]

theorem minor (r : Fin m) (l : Fin n) (e : F x y) :
    1000000*s ≤ B.diam (A₁ (atStep r l) x y) :=
  (mul_le_mul_of_nonneg_left (d₀.le r e) (by norm_num : (0:ℝ) ≤ 1000000)).trans (d₀.hi r l e)

end Blocks

end
end Voronoi.Stations
