import Voronoi.Ribbon.Scale

/-!
# A wide pair anywhere on the sphere fixes one angular reference
-/

namespace Voronoi.Ribbon

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {z : Finset S.label → R3} {g : Finset S.label → Finset S.label}
variable {f : ℕ → ℕ} {w : Finset S.label → ℝ}

structure Setup (P : Angles χ) (c ε M : ℝ) : Prop where
  pc : 0 < c
  cap : c ≤ 1
  pe : 0 < ε
  limit : ε ≤ 1/100
  big : 1 ≤ M
  fee : 1000000*(P.atQ 0).K*turnCost c < M

theorem setup (P : Angles χ) (pc : 0 < c) (cap : c ≤ 1) : ∃ ε M, Setup P c ε M :=
  ⟨1/100,max 1 (1000000*(P.atQ 0).K*turnCost c+1),pc,cap,by norm_num,le_rfl,
    le_max_left _ _,lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)⟩

theorem Setup.compare (a : Setup P c ε M) (l : 0 < A) (s : B ≤ A)
    (u : h*r ≤ turnCost c*(50000*A+50000*B)) :
    8*(P.atQ 0).K*h*r ≤ M*A := by
  have t := turn_pos a.pc
  have k : 0 < (P.atQ 0).K := by linarith only [(P.atQ 0).large]
  linarith only [mul_le_mul_of_nonneg_left u k.le,mul_lt_mul_of_pos_right a.fee l,
    mul_le_mul_of_nonneg_left s (mul_pos k t).le,mul_pos (mul_pos k t) l]

structure SiteData (P : Angles χ) (S : Sample R3 χ) (c ε M h θ : ℝ) : Prop where
  tune : Setup P c ε M
  patch : Patch S c M θ h
  fit : ∀ i ∈ S.M, 1000000*h ≤ (P.atQ 0).δ*S.d i
  upper : ∀ ⦃i j⦄, Pose S i → Pose S j → ‖view S i-view S j‖ ≤ 1 →
    h*‖view S i-view S j‖ ≤ turnCost c*(50000*mass S i+50000*mass S j)

structure Spot (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) : Prop
    extends Pose S i where
  pair : S.Hit i x y

structure ListTest (S : Sample R3 χ) (F : S.label → S.label → Prop) (P : Angles χ)
    (M : ℝ) where
  row : Rows S F ((P.atQ 0).b+1)
  spot : ∀ t e, Spot S (row t e) e.val.1 e.val.2
  near : ∀ t e, ∃ z ∈ row t e, ‖S.Q (row t e) z‖ ≤ S.d (row t e)/100
  cap : ∀ t v e f, ‖view S (row t e)-view S (row v f)‖ ≤ (P.atQ 0).δ/2
  later : ∀ t v, t < v → ∀ e f,
    jump M*‖S.X (row t e)‖ ≤ ‖S.X (row v f)‖ ∧
    ∃ z ∈ row v f, ‖S.Q (row v f) z‖ ≤ S.d (row t e)

theorem graph (q : ℕ) (z : SiteData P S c ε M h θ) (g : ListTest S F P M) :
    Sparse univ F q (P.labels (levels S.n)) := by
  by_cases used : ∃ x y, F x y
  case neg => exact Sparse.empty fun x y l => used ⟨x,y,l⟩
  obtain ⟨x,y,e₀⟩ := used
  let α := Fin ((P.atQ 0).b+1) × Edges S F
  let m := fun e : α => mass S (g.row e.1 e.2)
  have live : (univ : Finset α).Nonempty := ⟨(0,⟨(x,y),e₀⟩),mem_univ _⟩
  obtain ⟨o,_,least⟩ := exists_min_image _ m live
  let N := view S (g.row o.1 o.2)
  have upper (t e) : 8*(P.atQ 0).K*h*‖view S (g.row t e)-N‖ ≤ M*mass S (g.row t e) := by
    have d := z.upper (g.spot t e).toPose (g.spot o.1 o.2).toPose (show
        ‖view S (g.row t e)-N‖ ≤ 1 by linarith only [g.cap t o.1 e o.2,(P.atQ 0).small])
    exact z.tune.compare (g.spot t e).ma (least (t,e) (mem_univ _)) d
  have high (t e) : 2*h*‖view S (g.row t e)-N‖ ≤ M*mass S (g.row t e) := by
    linarith only [upper t e,mul_le_mul_of_nonneg_right (P.atQ 0).large
      (mul_nonneg z.patch.ph.le (norm_nonneg (view S (g.row t e)-N))),
      mul_nonneg z.patch.ph.le (norm_nonneg (view S (g.row t e)-N))]
  refine angular P q (g.spot o.1 o.2).unit true (fun t => g.row t.succ) ?_ ?_
  · intro t e
    have d := g.later 0 _ (Fin.succ_pos t) e e
    exact (z.patch.seen (g.spot 0 e).toPose (g.spot _ e).toPose (g.spot 0 e).pair
      (g.spot t.succ e).pair (P.atQ 0).pos (P.atQ 0).small (g.near 0 e)
      (z.fit _ (g.spot 0 e).mem) d.2 d.1 (g.cap _ _ _ _) (high 0 e)).1
  intro t u lt e f
  obtain ⟨k,v,hv,b⟩ := g.later _ _ (Fin.succ_lt_succ_iff.mpr lt) e f
  obtain ⟨x₀,h₀,r₀⟩ := g.near t.succ e
  have d := z.patch.lower (g.spot t.succ e).toPose (g.spot u.succ f).toPose
    h₀ hv r₀ b k
  have b₀ := norm_sub_le_norm_sub_add_norm_sub (view S (g.row t.succ e)) N (view S (g.row u.succ f))
  rw [norm_sub_rev N] at b₀
  change 4*(P.atQ 0).K*‖view S (g.row t.succ e)-N‖ ≤ ‖view S (g.row u.succ f)-N‖
  apply le_of_mul_le_mul_left _ z.patch.ph
  linarith only [mul_le_mul_of_nonneg_left b₀ z.patch.ph.le,high t.succ e,upper t.succ e,d]

end
end Voronoi.Ribbon
