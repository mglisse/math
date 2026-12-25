import Voronoi.ForwardFeet.Core

/-!
# All but one step without a large foot pass the angular test
-/

namespace Voronoi.ForwardFeet

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable ContactOrder
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N : R3} {t : Fin b ↪o Fin n}
variable {c₀ σ ξ : ℝ} {a₁ a₂ : Bool} {B : R3}

variable (q : Valid T V E L K)
include q

theorem escape (m : e ∈ E) (i : Fin n) :
    T.t e i false ≤ ‖T.U e i false‖ + 4 := by
  let a := q.direct m false
  let b := q.visit m i false
  have t := (norm_sub_le (normal S (T.X i e) (T.label e false)) (T.N e false))
  rw [Table.N,norm_normal b.mem b.left,norm_normal a.mem a.left] at t
  unfold Table.t Table.M
  rw [resolve a.mem b.mem]
  apply (norm_add_le _ _).trans
  apply add_le_add le_rfl
  rw [norm_smul,Real.norm_of_nonneg (S.positive_r _ b.mem).le]
  exact (mul_le_mul (q.band _ b.mem).2 t (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem short_travel (g : Scale c η) (m : e ∈ E) (w : ¬Large T c e i) :
    T.t e i false ≤ 8 := by
  have x := lt_of_not_ge (fun z => w ⟨false,z⟩)
  linarith only [x,escape q m i,mul_le_mul_of_nonneg_right g.half (q.pos e m i false).le]

theorem small_before (g : Scale c η) (h : 1 ≤ η*K) (p : Short T E η)
    (m : e ∈ E) (l : i < j) (u : ¬Large T c e i) (w : ¬Large T c e j) :
    LocalTilt.SmallAt T c e i := by
  have t : T.t e i false ≤ c := by
    apply (mul_le_mul_iff_right₀ (zero_lt_one.trans_le q.large)).mp
    rw [mul_comm K c]
    exact (q.later false e m e m rfl i j l false false).trans
      ((short_travel q g m w).trans (g.gap h))
  refine ⟨(p e m i).trans (mul_le_mul_of_nonneg_right g.le (q.pos e m i false).le),
    q.core _ m,q.outer _ m i,q.pos e m i false,t,?_⟩
  rintro x (rfl|rfl)
  · exact (lt_of_not_ge (fun a => u ⟨false,a⟩)).le
  exact (lt_of_not_ge (fun a => u ⟨true,a⟩)).le

end
end Voronoi.ForwardFeet
