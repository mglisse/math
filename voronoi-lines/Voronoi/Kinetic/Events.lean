import Voronoi.Kinetic.Stable

/-!
# A distinct critical time for each row and each sampled change
-/

namespace Voronoi.Kinetic

open Polynomial Set Filter
open scoped Classical Topology
noncomputable section

variable {α β τ : Type} {m n r : ℕ} {a b c d t u v w x y z R ε : ℝ}
variable {P Q : Polynomial ℝ} {M : α → Polynomial ℝ} {i k l h : α} {j : Fin m}

variable {z : Fin (r+1) → ℝ} {w : Fin (r+1) → α}

def Span (z : Fin (r+1) → ℝ) (u : Fin r) := Ioo (z u.castSucc) (z u.succ)

structure Event (M : α → Polynomial ℝ) (j : Fin m) (ε t : ℝ) (i k : α) : Prop where
  good : Stable M (m+1) ε t
  diff : i ≠ k
  tie : level (M i) j.val ε t = level (M k) j.val ε t
  below : ∀ l, level (M i) j.val ε t ≤ level (M l) j.val ε t

theorem Stable.cross_iff (s : Stable M (m+1) ε t) (j : Fin m) (i k) :
    cross (M i) (M k) j.val ε t = 0 ↔
      level (M i) j.val ε t = level (M k) j.val ε t := by
  rw [← sub_eq_zero (a:=level _ _ _ _),level_sub _ _ _ _ _ (s.right i) (s.right k),
    div_eq_zero_iff,or_iff_left (mul_pos (s.right _) (s.right _)).ne']

theorem Event.zero (h : Event M j ε t i k) : cross (M i) (M k) j.val ε t = 0 :=
  (h.good.cross_iff j i k).mpr h.tie

theorem Event.exact (e : Event M j ε t i k) (p : 0 < ε) (a : l ≠ i) (d : l ≠ k) :
    level (M i) j.val ε t < level (M l) j.val ε t := by
  refine (e.below _).lt_of_ne fun H => ?_
  have h := (e.good.cross_iff j l i).mpr H.symm
  exact (e.good.row (j:=j.castSucc) (j':=j.castSucc) p a e.diff h e.zero).2.elim a d

theorem Event.row {j' : Fin m} (e : Event M j ε t i k) (f : Event M j' ε t l h)
    (p : 0 < ε) : j = j' := by
  have v := e.good.row (j:=j.castSucc) (j':=j'.castSucc) p e.diff f.diff e.zero f.zero
  exact Fin.ext (congrArg (@Fin.val (m+1)) v.1)

theorem level_ct (P : Polynomial ℝ) {j : ℝ} (p : 0 < Xr P ε t) :
    ContinuousAt (fun x : ℝ × ℝ => level P j x.1 x.2) (ε,t) := by
  unfold level
  refine ContinuousAt.div (f:=fun x : ℝ × ℝ => residual P j x.1 x.2)
    (g:=fun x : ℝ × ℝ => Xr P x.1 x.2) ?_ ?_ p.ne'
  · unfold residual angle dx dy; fun_prop
  · unfold Xr dx; fun_prop

variable [Fintype α]

theorem between {a b : ℝ} (s : ∀ t ∈ Icc a b, Stable M (m+1) ε t)
    (ord : a < b) (d : i ≠ k)
    (A : ∀ l ≠ i, level (M i) j.val ε a < level (M l) j.val ε a)
    (B : level (M k) j.val ε b < level (M i) j.val ε b) :
    ∃ t ∈ Ioo a b, ∃ l, Event M j ε t i l := by
  have c (l) : ContinuousOn (level (M l) j.val ε) (Icc a b) := by
    intro x h
    exact ((level_ct (j:=j.val) _ ((s _ h).right l)).comp (f:=fun t => (ε,t))
      (x:=x) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨t,h,l,e,eq,g⟩ := switch_zero (f:=fun l t =>
    level (M l) j.val ε t - level (M i) j.val ε t) ord d.symm
    (fun l => (c l).sub (c i)) (fun l E => sub_pos.mpr (A l E)) (sub_neg.mpr B)
  refine ⟨t,h,l,s _ (Ioo_subset_Icc_self h),e.symm,(sub_eq_zero.mp eq).symm,fun l => ?_⟩
  by_cases f : l = i
  · rw [f]
  exact sub_nonneg.mp (g _ f)

def System (M : α → Polynomial ℝ) (z : Fin (r+1) → ℝ) (w : Fin (r+1) → α) (m : ℕ) (ε : ℝ) :=
  ∀ (j : Fin m) (u : Fin r), ∃ t ∈ Span z u, ∃ l, Event M j ε t (w u.castSucc) l

theorem Winners.many (H : Winners M z w) (g : Regular M Finset.univ)
    (inc : StrictMono z) (chg : ∀ h : Fin r, w h.castSucc ≠ w h.succ) (m : ℕ) :
    ∀ᶠ ε in 𝓝 (0:ℝ), System M z w m ε := by
  refine eventually_all.mpr fun j => eventually_all.mpr fun u => ?_
  have h (s) (k) : ∀ᶠ ε in 𝓝 (0:ℝ), k ≠ w s →
      level (M (w s)) j.val ε (z s) < level (M k) j.val ε (z s) := by
    by_cases D : k = w s
    · exact Eventually.of_forall fun _ f => (f D).elim
    have e (i) : ContinuousAt (fun ε => level (M i) j.val ε (z s)) 0 :=
      (level_ct (j:=j.val) _ (show 0 < Xr (M i) 0 (z s) by simp [Xr])).comp
        (f:=fun ε => (ε,z s)) (x:=0) (continuousAt_id.prodMk continuousAt_const)
    have r := H.wins s k D
    rw [← level_zero (H.degree _) j.val,← level_zero (H.degree k) j.val] at r
    exact ((e _).eventually_lt (e _) r).mono fun _ q _ => q
  have t : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ y ∈ Icc (z u.castSucc) (z u.succ), Stable M (m+1) ε y :=
    isCompact_Icc.eventually_forall_of_forall_eventually (fun y _ => g.stable H.degree (m+1) y)
  filter_upwards [t,eventually_all.mpr (h u.castSucc),h u.succ (w u.castSucc)] with ε S A B
  exact between S (inc Fin.castSucc_lt_succ) (chg u) A (B (chg u))

end
end Voronoi.Kinetic
