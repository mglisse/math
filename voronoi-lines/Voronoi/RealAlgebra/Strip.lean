import Voronoi.RealAlgebra.Zeros

/-!
# Inserting a polynomial between consecutive cuts

A limiting endpoint need not be approachable from a particular
side. Convexity of the derivative signs from a matching interior
point supplies the correct side.
-/

namespace Voronoi.RealAlgebra

open Polynomial Finset Filter Set
open scoped Classical Topology

variable {R : Type*} [CommRing R] {p q : R[X]} {s t : Finset R[X]}
variable {σ τ : R →+* ℝ} {a b c d x y z u v : ℝ} {n m : ℕ}

theorem eventually_same {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    (h : Tendsto f l (𝓝 a)) (ne : a ≠ 0) : ∀ᶠ i in l, Same a (f i) := by
  rcases ne.lt_or_gt with neg|pos
  · exact (h.eventually_lt_const neg).mono fun _ lt => .of_neg neg lt
  · exact (h.eventually_const_lt pos).mono fun _ lt => .of_pos pos lt

theorem weak_strict (closed : ClosedUnderDeriv s) (h : WeakAt s σ a b)
    (ne : up σ b p ≠ 0) :
    ∃ c, Agrees s (up σ a) (up σ c) ∧ Same (up σ b p) (up σ c p) := by
  have v := eventually_same (continuous_up σ p).continuousAt ne
  rcases lt_trichotomy a b with l|rfl|r
  · obtain ⟨c,m,hc⟩ := ((v.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_set.mpr (Ioo_mem_nhdsLT l))).exists
    exact ⟨c,thom closed h _ (.inl hc),m⟩
  · exact ⟨a,.refl _ _,.refl _⟩
  · obtain ⟨c,m,hc⟩ := ((v.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_set.mpr (Ioo_mem_nhdsGT r))).exists
    exact ⟨c,thom closed h _ (.inr hc),m⟩

theorem strict_between (l : a < x) (r : x < b) (der : derivative p ∈ s)
    (nz : (derivative p).map σ ≠ 0) (clear : ∀ z ∈ Ioo a b, z ∉ zeros s σ) :
    up σ a p < up σ x p ∧ up σ x p < up σ b p ∨
    up σ b p < up σ x p ∧ up σ x p < up σ a p := by
  have pos (z) (hz : z ∈ Ioo a b) : up σ z (derivative p) ≠ 0 :=
    fun e => clear _ hz (mem_zeros.mpr ⟨_,der,nz,e⟩)
  have f := derivative_between σ p l r (fun _ hz _ hw =>
    same_without_zero (continuous_up _ _) (fun t ht =>
      pos _ (Set.ordConnected_Ioo.uIcc_subset hz hw ht)))
  obtain ⟨c,m,h⟩ := change_sign σ p l
  have dif := (h.zero.not.mpr (pos c ⟨m.1,m.2.trans r⟩))
  have g := f.neg
  have e := f.pos
  grind

theorem fill (closed : ClosedUnderDeriv s) (h : Agrees s (up σ x) (up τ y))
    (bounds : a < up σ x p ∧ up σ x p < b)
    (low : a ≠ 0 → ∃ z, Agrees s (up τ y) (up τ z) ∧ Same a (up τ z p))
    (high : b ≠ 0 → ∃ z, Agrees s (up τ y) (up τ z) ∧ Same b (up τ z p)) :
    ∃ z, Agrees s (up σ x) (up τ z) ∧ Same (up σ x p) (up τ z p) := by
  rcases lt_trichotomy (up σ x p) 0 with lt|eq|gt
  · have neg := bounds.1.trans lt
    obtain ⟨z,m,g⟩ := low neg.ne
    exact ⟨z,h.trans m,.of_neg lt (g.neg.mp neg)⟩
  · have neg := bounds.1.trans_eq eq
    have pos := eq.symm.trans_lt bounds.2
    obtain ⟨u,i,l⟩ := low neg.ne
    obtain ⟨v,j,r⟩ := high pos.ne'
    have m : (0:ℝ) ∈ Set.uIcc (up τ u p) (up τ v p) :=
      Set.mem_uIcc.mpr (.inl ⟨(l.neg.mp neg).le,(r.pos.mp pos).le⟩)
    obtain ⟨z,hz,w⟩ := intermediate_value_uIcc
      (a:=u) (b:=v) (continuous_up τ p).continuousOn m
    change up τ z p = 0 at w
    exact ⟨z,(h.trans i).trans (convex_signs closed (i.symm.trans j) hz),by rw [eq,w]⟩
  · have pos := gt.trans bounds.2
    obtain ⟨z,m,g⟩ := high pos.ne'
    exact ⟨z,h.trans m,.of_pos gt (g.pos.mp pos)⟩

theorem strip (closed : ClosedUnderDeriv s) (der : derivative p ∈ s)
    (nz : (derivative p).map σ ≠ 0)
    (h : Agrees s (up σ x) (up τ y)) (l : a < x) (r : x < b)
    (clear : ∀ z ∈ Ioo a b, z ∉ zeros s σ)
    (left : Agrees s (up σ a) (up τ u)) (right : Agrees s (up σ b) (up τ v))
    (L : Same (up σ a p) (up τ u p)) (H : Same (up σ b p) (up τ v p)) :
    ∃ z, Agrees s (up σ x) (up τ z) ∧ Same (up σ x p) (up τ z p) := by
  have low (ne : up σ a p ≠ 0) :
      ∃ z, Agrees s (up τ y) (up τ z) ∧ Same (up σ a p) (up τ z p) := by
    obtain ⟨z,m,g⟩ := weak_strict closed ((weak_left l r clear).transfer h left) (L.zero.not.mp ne)
    exact ⟨z,m,L.trans g⟩
  have high (ne : up σ b p ≠ 0) :
      ∃ z, Agrees s (up τ y) (up τ z) ∧ Same (up σ b p) (up τ z p) := by
    obtain ⟨z,m,g⟩ := weak_strict closed ((weak_right l r clear).transfer h right) (H.zero.not.mp ne)
    exact ⟨z,m,H.trans g⟩
  rcases strict_between l r der nz clear with b|b
  · exact fill closed h b low high
  · exact fill closed h b high low

end Voronoi.RealAlgebra
