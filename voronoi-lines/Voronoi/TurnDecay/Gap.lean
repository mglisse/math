import Voronoi.TurnDecay.Ratio

/-!
# A fixed waiting time forces an arbitrary drop
-/

namespace Voronoi.TurnDecay

open Finset Exponent
open scoped Classical
noncomputable section

variable {n m b L : ℕ} {Z β : Type} {E F : Finset Z} {V : Bool → Z → β} {e z : Z}
variable {i j k l : Fin n} {a : Bool} {K G M A B R ε δ : ℝ}
variable {P : Fin n → Z → R3} {w : Fin n → Z → ℝ} {t : Fin b ↪o Fin n}

def Delay (K G : ℝ) (b : ℕ) :=
  ∀ {Z β : Type} {n : ℕ} {V : Bool → Z → β} {E : Finset Z}
    {P : Fin n → Z → R3} {w : Fin n → Z → ℝ}, Data V E P w K →
    ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
      ∀ i j k, i.val+b ≤ j.val → j < k → G*w j z ≤ w i e

theorem delay (pk : 1 ≤ K) (pg : 0 < G) : ∃ b, 0 < b ∧ Delay K G b := by
  have p := zero_lt_one.trans_le pk
  let ε := 1/(G*(2*K^3))
  obtain ⟨b,h,u⟩ := ball K (by unfold ε; positivity : 0 < ε)
  refine ⟨b,h,?_⟩
  intro Z β n V E P w d a e m z l eq i j k size last
  let t (r : Fin b) : Fin n := ⟨i.val+r.val,by omega⟩
  have lt (r : Fin b) : t r < j := by
    change i.val+r.val < j.val
    omega
  have near (r : Fin b) : ‖P (t r) e-P i e‖ ≤ K*w i e :=
    d.nearby m (show i ≤ t r from Nat.le_add_right ..)
  obtain ⟨r,s,le,g⟩ := u (fun r => P (t r) e) (d.pos _ m i) near
  have q : t r < t s := Nat.add_lt_add_left le _
  have f := d.bound m l eq (lt r) last q
  refine (mul_le_mul_of_nonneg_left f pg.le).trans ?_
  unfold ε at g
  rw [← mul_assoc,← le_div_iff₀' (by positivity : 0 < G*(2*K^3))]
  simpa only [div_eq_inv_mul,mul_one] using g.le

end
end Voronoi.TurnDecay
