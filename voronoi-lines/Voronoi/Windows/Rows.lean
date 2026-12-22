import Voronoi.Windows.Roots

/-!
# Removing the first two diameter bands in every pressure range
-/

namespace Voronoi.Windows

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

variable {y₀ y₁ : Finset S.label → Finset S.label}
open Plateaus (Step Cross Axes)
open Plateaus (Again bands)
variable {u₀ : Finset S.label → ℝ}
structure Twin (P : Angles χ) (S : Sample R3 χ) (c ε η J δ : ℝ)
    (a t h w : Finset S.label → ℝ) : Prop
    extends Group S c J a t where
  sized : Sized P S t w
  setup : Setup c ε η J
  choice : 128000000*c ≤ 1
  pd : 0 < δ
  cheap : δ ≤ η
  pos : ∀ i ∈ S.M, 0 < h i
  width : ∀ i ∈ S.M, h i ≤ a i*S.d i ∧ a i*S.d i ≤ 2*h i
  pressure : ∀ i ∈ S.M, 0 < w i ∧ t i ≤ 2*w i
  diameter : ∀ i ∈ S.M, ∀ j ∈ S.M, Dyadic.idx (S.d i) < Dyadic.idx (S.d j) →
    2*S.d i ≤ S.d j ∧ h i ≤ h j ∧ w i ≤ w j ∧
    10000000000000000*J*S.d i ≤ η*(FixedWidth.fraction δ*S.d j)
  jump : ∀ i ∈ S.M, ∀ j ∈ S.M, h i < h j →
    10000000000000000*J*(a i*S.d i) ≤ δ*(a j*S.d j)
  time : ∀ i ∈ S.M, ∀ j ∈ S.M, w i < w j →
    10000000000000000*J*t i ≤ δ*t j

namespace Twin
variable (p : Twin P S c ε η J δ a t h w)
include p

theorem sub (b : I ⊆ S.M) : Twin P (S.within I b) c ε η J δ a t h w := by
  obtain ⟨U,u⟩ := p.sized.cap
  exact ⟨p.toGroup.sub b,⟨fun _ m => p.sized.low _ (b m),fun _ m => p.sized.high _ (b m),
    U,u.unit,fun _ m => u.near _ (b m)⟩,p.setup,p.choice,p.pd,p.cheap,
    fun _ m => p.pos _ (b m),fun _ m => p.width _ (b m),fun _ m => p.pressure _ (b m),
    fun _ m _ l => p.diameter _ (b m) _ (b l),fun _ m _ l => p.jump _ (b m) _ (b l),
    fun _ m _ l => p.time _ (b m) _ (b l)⟩

theorem first (b : I ⊆ S.M) (all : ∀ i ∈ I, ¬Again S w i) :
    Plateaus.Ordered (S.within I b) c ε η J δ a t h := by
  have v := p.sub b
  refine ⟨v.toGroup,p.setup,p.choice,p.pd,p.cheap,v.pos,v.width,?_,v.jump⟩
  intro i mi j mj e
  obtain ⟨d,l,u,f⟩ := v.diameter _ mi _ mj e
  exact ⟨d,l,f,v.time _ mi _ mj (u.lt_of_ne (fun eq => all _ mj ⟨i,b mi,e,eq⟩))⟩

theorem order (mi : i ∈ S.M) (_mj : j ∈ S.M) (u : Again S w j) (e : w i < w j) :
    Dyadic.idx (S.d i) < Dyadic.idx (S.d j) := by
  obtain ⟨k,m,g,y⟩ := u
  by_contra! deny
  exact e.not_ge (y ▸ (p.diameter _ m _ mi (g.trans_le deny)).2.2.1)

theorem identity (mi : i ∈ S.M) : S.d i ^ 2 = t i*(a i*S.d i) := by
  rw [← mul_assoc,← p.size _ mi,pow_two]

theorem strict (mi : i ∈ S.M) (mj : j ∈ S.M)
    (e : Dyadic.idx (S.d i) < Dyadic.idx (S.d j)) (eq : w i = w j) : h i < h j := by
  obtain ⟨_,_,_,l⟩ := p.diameter _ mi _ mj e
  have d := S.positive_d _ mi
  have f := S.positive_d _ mj
  have v : 2*S.d i < S.d j := by
    unfold FixedWidth.fraction at l
    linarith only [l,d,f,mul_le_mul_of_nonneg_right p.setup.high d.le,
      mul_le_mul_of_nonneg_right p.setup.hc (mul_pos p.pd f).le,
      mul_le_mul_of_nonneg_right (p.cheap.trans p.setup.hc) f.le]
  by_contra! deny
  have g : t j ≤ 2*t i := by linarith only [(p.pressure _ mj).2,eq,p.sized.low _ mi]
  have z : a j*S.d j ≤ 2*(a i*S.d i) := by
    linarith only [deny,(p.width _ mj).2,(p.width _ mi).1]
  have l := mul_le_mul g z (mul_pos (p.pa _ mj) f).le (by linarith only [p.pt _ mi])
  nlinarith only [p.identity mi,p.identity mj,l,
    pow_lt_pow_left₀ v (by linarith only [d]) (by decide : (2:ℕ) ≠ 0)]

theorem late (all : ∀ i ∈ S.M, ∀ j ∈ S.M, w i < w j →
    Dyadic.idx (S.d i) < Dyadic.idx (S.d j)) (b : I ⊆ S.M) (again : ∀ i ∈ I, Again S w i) :
    Data (S.within I b) c ε η J δ a t w := by
  have v := p.sub b
  refine ⟨⟨v.toGroup,p.setup,p.choice,p.pd,p.cheap,fun _ m => (v.pressure _ m).1,?_,?_⟩,
    v.time⟩
  · intro i mi j mj d
    exact (p.diameter _ (b mi) _ (b mj) (bands (S.positive_d _ (b mi)) d)).2.2.2
  intro i mi j mj lt
  obtain ⟨k,m,e,y⟩ := again _ mj
  have u := all _ (b mi) _ m (lt.trans_eq y.symm)
  have f := (p.diameter _ (b mi) _ m u).2.1.trans_lt (p.strict m (b mj) e y)
  have z := mul_pos (p.pa _ (b mi)) (S.positive_d _ (b mi))
  refine ⟨(p.diameter _ (b mi) _ (b mj) (u.trans e)).1,?_⟩
  change 1000000*(a i*S.d i) ≤ δ*(a j*S.d j)
  linarith only [p.jump _ (b mi) _ (b mj) f,mul_le_mul_of_nonneg_right p.setup.high z.le,z]

end Twin

end
end Voronoi.Windows
