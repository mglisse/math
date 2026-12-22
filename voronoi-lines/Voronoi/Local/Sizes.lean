import Voronoi.Local.Offers

/-!
# The report fits the diameter and pressure bounds
-/

namespace Voronoi.Local

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {A₀ : Finset R3} {C₀ : Finset S.label → Finset R3} {r₀ : Finset S.label → ℕ}
variable {F₀ : Finset (Finset S.label)} {o : Finset S.label → Finset S.label}
open Stations

namespace Offers
variable (v : Offers P S c ε η J δ a t C₀ r₀ I root n F₀ o w p)
include v

theorem source (mi : i ∈ F₀) : i ∈ S.M := v.inside (v.sub mi)
theorem place (mi : i ∈ F₀) : o i ∈ S.M := (v.offer _ mi).mem
theorem base (mi : i ∈ F₀) : root i ∈ S.M := v.mem (v.sub mi)
theorem own (mi : i ∈ F₀) (hx : x ∈ i) : S.Q i x ∈ C₀ (o i) :=
  (v.offer _ mi).sub (v.cells.mem _ (v.source mi) x hx)
theorem anchor (mi : i ∈ F₀) (hx : x ∈ i) : S.Q i x ∈ C₀ (root i) :=
  v.cell (v.sub mi) (v.cells.mem _ (v.source mi) x hx)

theorem sizes (mi : i ∈ F₀) : row S (o i) ≤ w i ∧ w i ≤ 2*row S (o i) := by
  rcases v.kind with h|h
  · rw [(h _ mi).2.1]
    exact ⟨by linarith only [pos S (o i)],le_rfl⟩
  rw [(h _ mi).2.1]
  exact ⟨le_rfl,by linarith only [pos S (o i)]⟩

theorem ps (mi : i ∈ F₀) : 0 < w i := (pos S (o i)).trans_le (v.sizes mi).1

theorem start (mi : i ∈ F₀) : Falling.left P S (o i) ≤ t (root i) := by
  obtain ⟨x,hx⟩ := v.layers.nonempty _ (v.source mi)
  have f := v.offer _ mi
  exact v.layers.together _ (v.base mi) _ f.mem (v.cell (v.sub mi) hx) (f.sub hx) f.level

theorem duration (mi : i ∈ F₀) : w i ≤ t (root i) :=
  (v.sizes mi).2.trans (left_bound P (v.start mi))

theorem amount (mi : i ∈ F₀) : S.d (root i) ≤ p i ∧ p i ≤ t (root i) := by
  have b := v.toOrdinary.le (v.base mi)
  rcases v.kind with h|h
  · rw [(h _ mi).2.2.1]
    exact ⟨b,le_rfl⟩
  rw [(h _ mi).2.2.1]
  exact ⟨le_rfl,b⟩

theorem below (mi : i ∈ F₀) (other : Other S C₀ r₀ root o w p i) :
    w i ≤ S.d (root i) ∧ S.d i ≤ (η/100000)*w i := by
  have u := v.offer _ mi
  have e := u.level.symm.trans_lt (v.higher (v.sub mi) other.1)
  have z := v.between (v.source mi) u.mem u.sub e
  rw [other.2.1]
  exact ⟨(other.2.2.2 _ (v.available (v.sub mi))).trans (limits (v.base mi)).1,
    v.toRegion.short (v.source mi) u.mem z⟩

theorem fit (mi : i ∈ F₀) : S.d i ≤ w i ∧ w i ≤ p i := by
  rcases v.kind with h|h
  · refine ⟨?_,(v.duration mi).trans_eq (h _ mi).2.2.1.symm⟩
    rw [(h _ mi).2.1]
    exact (limits (v.source mi)).2.trans (mul_le_mul_of_nonneg_left (v.offer _ mi).lower
      (by norm_num))
  obtain ⟨l,u⟩ := v.below mi (h _ mi)
  refine ⟨u.trans (mul_le_of_le_one_left (v.ps mi).le ?_),l.trans (v.amount mi).1⟩
  linarith only [v.setup.hc]

theorem one_band (mi : i ∈ F₀) (mj : j ∈ F₀)
    (hi : w i ∈ Set.Icc D (2*D)) (hj : w j ∈ Set.Icc D (2*D)) : w i = w j := by
  rcases v.kind with h|h
  · rw [(h _ mi).2.1] at hi ⊢
    rw [(h _ mj).2.1] at hj ⊢
    have e := v.one (D:=D/2) (v.place mi) (v.place mj)
      ⟨by linarith only [hi.1],by linarith only [hi.2]⟩
      ⟨by linarith only [hj.1],by linarith only [hj.2]⟩
    rw [e]
  rw [(h _ mi).2.1] at hi ⊢
  rw [(h _ mj).2.1] at hj ⊢
  exact v.one (v.place mi) (v.place mj) hi hj

end Offers

end
end Voronoi.Local
