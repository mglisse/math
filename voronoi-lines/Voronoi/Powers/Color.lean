import Voronoi.Powers.Test

/-!
# Each surviving subset has a narrow range of possible colors
-/

namespace Voronoi.Powers

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}

open ShortPairs

structure Colors (S : Sample R3 χ) (m : ℕ) (b : Finset S.label → ℕ)
    (z₀ : Finset S.label → Finset S.label → ℕ) : Prop where
  valid : Subsets.Assigned S test z₀
  first : ∀ i ∈ S.M, ∀ T ⊆ i, 3 ≤ T.card → b i ≤ z₀ i T + 2
  last : ∀ i ∈ S.M, ∀ T ⊆ i, 3 ≤ T.card → z₀ i T ≤ b i+m

theorem choose_color (h : Bounds S m b₀') (mi : i ∈ S.M) (sub : T₀ ⊆ i) (sz : 3 ≤ T₀.card) :
    ∃ n, test n S.L T₀ (S.X i) ∧ b₀' i ≤ n+2 ∧ n ≤ b₀' i+m := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < T₀.card by omega)
  let w := Visits.width S i T₀
  have p : 0 < w := Visits.positive mi sub (by omega)
  have f : S.Hit i x y := ⟨mi,sub hx,sub hy,ne⟩
  have u : width S i x y ≤ w := max_le (Visits.upper _ hx hy) (Visits.upper _ hy hx)
  have high := (h.wide f).trans (mul_le_mul_of_nonneg_left u (pos _).le)
  let P₀ (n : ℕ) := ∀ a ∈ T₀, ∀ b ∈ T₀,
    dist (S.Q i a) (S.Q i b) ≤ ceiling n*w
  have e : P₀ (b₀' i+m) :=
    fun a l b r => ((S.s.mark _ mi).spread a (sub l) b (sub r)).trans high
  have ex : ∃ n, P₀ n := ⟨_,e⟩
  let n := Nat.find ex
  have b : P₀ n := Nat.find_spec ex
  have d := Visits.measured (S:=S) i (show T₀.Nonempty from ⟨_,hx⟩)
  obtain ⟨v,mv,z,mz,l⟩ := d.1
  change w ≤ ‖side S i v z‖ at l
  have r : w ≤ dist (S.Q i v) (S.Q i z) := by
    rw [dist_comm,dist_eq_norm]
    exact l.trans (side_le _ _ _ _)
  refine ⟨n,⟨w,d,p,?_,b⟩,?_,Nat.find_min' ex e⟩
  · cases t : n with
    | zero => exact ⟨v,mv,z,mz,by simpa only [Precision.lower,one_mul] using r⟩
    | succ k =>
      have bad : ¬P₀ k := Nat.find_min ex (show k < n by omega)
      unfold P₀ at bad
      push Not at bad
      obtain ⟨a,ma,b,mb,s⟩ := bad
      exact ⟨a,ma,b,mb,s.le⟩
  apply inc.le_iff_le.mp
  apply le_of_mul_le_mul_right _ p
  obtain ⟨u,mu,u',mu',w₀⟩ := h.thin i mi T₀ sub sz v mv z mz
  have a := (mul_le_mul_of_nonneg_left l (pos (b₀' i)).le).trans w₀
  have g := b u' mu' u mu
  rw [dist_eq_norm] at g
  unfold length at a
  linarith only [a,g,mul_le_mul_of_nonneg_right (allowance n) p.le,mul_pos (pos n) p]

theorem colors (h : Bounds S m b₀') : ∃ z, Colors S m b₀' z := by
  choose! z a b c using fun i mi T sub u => choose_color h (i:=i) (T₀:=T) mi sub u
  exact ⟨z,a,b,c⟩

end
end Voronoi.Powers
