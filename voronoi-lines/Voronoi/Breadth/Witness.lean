import Voronoi.Breadth.Far

/-!
# A transverse direction and a pressure estimate available at every contact
-/

namespace Voronoi.Breadth

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}

structure Useful (S : Sample R3 χ) (c ε D : ℝ) (i : Finset S.label) (x : S.label)
    (V : R3) : Prop where
  unit : ‖V‖ = 1
  across : |inner ℝ (S.L x).u V| ≤ 1-100*c
  tilt : |inner ℝ V (normal S i x)| ≤ 4*c
  push : ∀ j ∈ S.M, ∀ y ∈ j, ‖S.Q j y-S.Q i x‖ ≤ 2*ε*D →
    Force c D (S.r i) (S.r j) (normal S i x) (normal S j y) V

theorem tilt (m : k ∈ S.M) (z : u ∈ k) (t : v ∈ k)
    (p : 0 < ‖S.Q k v-S.Q k u‖) (d : S.d k ≤ c*S.r k) :
    |inner ℝ (Frame.direction (S.Q k v-S.Q k u)) (normal S k u)| ≤ c := by
  have b : ‖S.Q k v-S.Q k u‖ ≤ S.d k := by
    rw [← dist_eq_norm]; exact (S.s.mark _ m).spread _ t _ z
  apply le_of_mul_le_mul_right _ p
  rw [real_inner_comm (normal S k u),coord p]
  apply le_of_mul_le_mul_left _ (S.positive_r k m)
  have r : 0 ≤ inner ℝ (normal S k u) (S.Q k v-S.Q k u) := by
    apply nonneg_of_mul_nonneg_right _ (mul_pos (by norm_num : (0:ℝ)<2) (S.positive_r _ m))
    rw [chord m z t]
    exact sq_nonneg _
  rw [abs_of_nonneg r]
  linarith only [chord m z t,mul_le_mul_of_nonneg_right (b.trans d) p.le,
    sq_nonneg ‖S.Q k v-S.Q k u‖]

theorem within_band (m : i ∈ S.M) (n : j ∈ S.M) (a : Guard.band S i = Guard.band S j) :
    S.r i ≤ 2*S.r j :=
  (Dyadic.band (S.positive_r _ m) (x:=S.r j) a).2.trans
    (mul_le_mul_of_nonneg_left (Dyadic.lower (S.positive_r _ n)) (by norm_num))

theorem witness (p : Setup c ε η J) (f : Far S c)
    (slim : ∀ i ∈ S.M, S.d i ≤ c*S.r i)
    (m : i ∈ S.M) (l : x ∈ i) (a : Loan S η D i k) :
    ∃ V, Useful S c ε D i x V := by
  obtain ⟨y,hy,b,n⟩ := a.close x l
  obtain ⟨v,hv,t,cr⟩ := f k a.mem y hy
  rw [a.size] at t
  have pc := p.pos
  have pd : 0 < D := a.size ▸ S.positive_d k a.mem
  have h := lt_of_lt_of_le (by positivity : 0 < 100*c*D) t
  let V := Frame.direction (S.Q k v-S.Q k y)
  have un : ‖V‖ = 1 := Frame.dir_unit h
  have r := within_band a.mem m a.band
  have d : ‖S.Q k v-S.Q k y‖ ≤ D := by
    rw [← a.size,← dist_eq_norm]
    exact (S.s.mark _ a.mem).spread _ hv _ hy
  refine ⟨V,un,cr i m x l,?_,?_⟩
  · have g := tilt a.mem hy hv h (slim _ a.mem)
    change |inner ℝ V (normal S k y)| ≤ c at g
    have e := abs_real_inner_le_norm V (normal S i x-normal S k y)
    rw [un,one_mul,inner_sub_right] at e
    have bound : ‖normal S i x-normal S k y‖ ≤ 2*c := by
      apply le_of_mul_le_mul_left _ (S.positive_r _ m)
      linarith only [n,mul_le_mul_of_nonneg_right p.hc pd.le,
        slim k a.mem,a.size,mul_le_mul_of_nonneg_left r pc.le]
    linarith only [abs_sub_abs_le_abs_sub (inner ℝ V (normal S i x))
      (inner ℝ V (normal S k y)),e,bound,g,pc]
  intro j u₀ z z₀ close
  refine pressure p pd (S.positive_r _ m) (S.positive_r _ a.mem) r (S.positive_r _ u₀)
    ?_ n t d (Frame.dir_eq h) (chord a.mem hy hv)
    (support a.mem hy j z) (support u₀ z₀ k v)
  linarith only [close,b,mul_le_mul_of_nonneg_right p.eh pd.le,
    norm_sub_le_norm_sub_add_norm_sub (S.Q j z) (S.Q i x) (S.Q k y)]

end
end Voronoi.Breadth
