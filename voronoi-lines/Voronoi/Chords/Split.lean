import Voronoi.Chords.Branches

/-!
# Separating the two regimes with one reserved middle step
-/

namespace Voronoi.Chords

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle Copies
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N T X Y U V W O : R3} {a b d m r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}

def center (n : ℕ) : Fin (2*n+1) := ⟨n,by omega⟩
def early (n : ℕ) : Fin n → Fin (2*n+1) := part (by omega)
def late (n : ℕ) (i : Fin n) : Fin (2*n+1) := ⟨n+1+i.val,by omega⟩

theorem mono_late (n : ℕ) : StrictMono (late n) := by
  intro i j h
  exact Nat.add_lt_add_left h _

theorem Control.spare (p : Control c B A K R) :
    10000000000 ≤ c^2*R ∧ 2 ≤ allowance (c/400)*R := by
  have pos := pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos (by norm_num) p.pa) p.wide)
    (pow_pos p.pc 10).le
  have h (n : ℕ) (k : n ≤ 10) : c^10*R ≤ c^n*R :=
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one p.pc.le p.cap k) pos.le
  unfold allowance
  constructor
  · linarith only [p.wide,h 2 (by decide),p.ample]
  linarith only [p.wide,h 4 (by decide),p.ample]

variable {W₀ : Table S (2*n+1)}

def Lower (S : Sample R3 χ) (W₀ : Table S (2*n+1)) (x y : S.label) :=
  width S x y ≤ slope S x y*S.d (W₀ (center n) x y)

theorem later_below (p : Reserved S F W₀ c δ B A K R) (sub : ∀ ⦃x y⦄, G x y → F x y)
    (lo : ∀ ⦃x y⦄, G x y → Lower S W₀ x y) :
    Below S G (pass W₀ (late n)) c := by
  intro x y u v e f t
  have a : center n < late n t := Fin.lt_def.mpr (by unfold center late; dsimp; omega)
  have l := p.grow (sub e) (sub f) a
  have b := p.mixed (sub e) (center n)
  have d := mul_pos b.ps b.pd
  have h := lo e
  unfold Lower at h
  unfold Low pass
  simp only [Function.comp_apply]
  constructor
  · linarith only [h,mul_le_mul_of_nonneg_right p.bound.spare.1 d.le,d,
      mul_le_mul_of_nonneg_left l (mul_pos (pow_pos b.pc 2) b.ps).le]
  linarith only [h,mul_le_mul_of_nonneg_right p.bound.spare.2 d.le,
    mul_le_mul_of_nonneg_left l (mul_pos (allowance_pos (div_pos b.pc (by norm_num : (0:ℝ) < 400))) b.ps).le]

theorem earlier_above (p : Reserved S F W₀ c δ B A K R) (sub : ∀ ⦃x y⦄, G x y → F x y)
    (hi : ∀ ⦃x y⦄, G x y → ¬Lower S W₀ x y) :
    Above S G (pass W₀ (early n)) c := by
  intro x y u v e f t
  have a : early n t < center n := t.isLt
  have l := p.grow (sub f) (sub e) a
  have b := p.mixed (sub e) (center n)
  have d := mul_pos b.ps (p.mixed (sub f) (early n t)).pd
  have h := hi e
  unfold Lower at h
  unfold High pass
  simp only [Function.comp_apply]
  linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge h) (sq_nonneg c),
    mul_le_mul_of_nonneg_right p.bound.spare.1 d.le,
    mul_le_mul_of_nonneg_left l (mul_pos (pow_pos b.pc 2) b.ps).le]

theorem Tests.mixed (d : Tests P c B K R) (V : Motion χ) {W₀ : Table S (2*d.rows V+1)}
    (p : Reserved S F W₀ c (P.atQ 0).δ B A K R)
    (left : ∀ x y, π₀ (name x y) = x)
    (l : Locked S name K (slope S)) (v : Locked S name K (volume S)) :
    Price π₀ name F (d.branch V (levels S.n)+d.branch V (levels S.n)) := by
  let G := fun x y => F x y ∧ Lower S W₀ x y
  let H := fun x y => F x y ∧ ¬Lower S W₀ x y
  have g : ∀ ⦃x y⦄, G x y → F x y := fun _ _ h => h.1
  have h : ∀ ⦃x y⦄, H x y → F x y := fun _ _ t => t.1
  have b := d.low V (p.take g (mono_late _)) (later_below p g (fun _ _ z => z.2)) left l
  have a := d.high V (p.take h (mono_part (by omega : d.rows V ≤ 2*d.rows V+1)))
    (earlier_above p h (fun _ _ z => z.2)) left v
  exact (b.union a).mono fun x y e => (em (Lower S W₀ x y)).imp (And.intro e) (And.intro e)

end
end Voronoi.Chords
