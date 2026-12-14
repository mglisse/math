import Voronoi.Exponent.Positions
import Mathlib.Data.Int.Log

/-!
# Dyadic bands at arbitrary scales

Before building the ordered tree, one can partition by the dyadic
exponent modulo a fixed integer. This ensures the required separation
even for consecutive occupied bands. It also keeps the original
factor of two within a terminal band.
-/

namespace Voronoi.Exponent.Nearest

open Finset Count Budget
open scoped Classical

variable {χ : Option ℕ}
variable {α E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m q b l J : ℕ} {K : ℝ} {M : Finset α} {x y : ℝ}

namespace Dyadic

noncomputable def idx (x : ℝ) := Int.log 2 x

theorem lower (p : 0 < x) : (2:ℝ)^idx x ≤ x := by
  simpa only [idx,Nat.cast_ofNat] using Int.zpow_log_le_self (by decide : 1 < 2) p

theorem upper (x : ℝ) : x < (2:ℝ)^(idx x+1) := by
  simpa only [idx,Nat.cast_ofNat] using Int.lt_zpow_succ_log_self (by decide : 1 < 2) x

theorem band (p : 0 < y) (same : idx y = idx x) : y ∈ Set.Icc ((2:ℝ)^idx x)
    (2*(2:ℝ)^idx x) := by
  rw [← same]
  have h := upper y
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one,mul_comm] at h
  exact ⟨lower p,h.le⟩

noncomputable def color (J : ℕ) (x : ℝ) : Fin (J+1) :=
  ⟨(idx x % (J+1 : ℤ)).toNat,by
    have := Int.emod_lt_of_pos (idx x) (show (0:ℤ) < J+1 by omega)
    omega⟩

theorem gap (big : K ≤ 2^J) (p : 0 < x) (r : 0 < y)
    (eq : color J x = color J y) (lt : idx x < idx y) : K*x < y := by
  have pos : (0:ℤ) < J+1 := by omega
  have same : idx x % (J+1 : ℤ) = idx y % (J+1 : ℤ) := by
    have a := congrArg Fin.val eq
    dsimp only [color] at a
    have := Int.emod_nonneg (idx x) pos.ne'
    have := Int.emod_nonneg (idx y) pos.ne'
    omega
  have dv : (J+1 : ℤ) ∣ idx y-idx x := by
    rw [Int.dvd_iff_emod_eq_zero,Int.sub_emod,same,sub_self,Int.zero_emod]
  have d := Int.le_of_dvd (sub_pos.mpr lt) dv
  have le : (J:ℤ)+(idx x+1) ≤ idx y := by omega
  calc
    K*x ≤ 2^J*x := mul_le_mul_of_nonneg_right big p.le
    _ < 2^J*(2:ℝ)^(idx x+1) := mul_lt_mul_of_pos_left (upper x) (by positivity)
    _ = (2:ℝ)^((J:ℤ)+(idx x+1)) := by
      rw [← zpow_natCast,← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    _ ≤ (2:ℝ)^(idx y) := zpow_le_zpow_right₀ (by norm_num) le
    _ ≤ y := lower r

end Dyadic

def OneBand (M : Finset α) (f : α → ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ i ∈ M, f i ∈ Set.Icc D (2*D)

structure Series (S : Sample E χ) (f : Finset S.label → ℝ) (b : ℕ) (K : ℝ) where
  part : Fin b → Finset (Finset S.label)
  sub : ∀ t, part t ⊆ S.M
  full : ∀ t, (part t).Nonempty
  gaps : ∀ ⦃t u⦄, t < u → ∀ i ∈ part t, ∀ j ∈ part u, K*f i < f j

namespace Series

variable {S : Sample E χ} {f : Finset S.label → ℝ}

def record (A : Series S f b K) (x y : S.label) :=
  ∀ t, ∃ i ∈ A.part t, S.Hit i x y

def extend {U : Finset (Finset S.label)} {sub : U ⊆ S.M}
    (A : Series (S.within U sub) f b K) : Series S f b K where
  part := A.part
  sub t := (A.sub t).trans sub
  full := A.full
  gaps := A.gaps

theorem extend_record {U : Finset (Finset S.label)} {sub : U ⊆ S.M}
    {A : Series (S.within U sub) f b K} ⦃x y⦄
    (r : A.record x y) : A.extend.record x y := by
  intro t
  obtain ⟨i,hi,z⟩ := r t
  exact ⟨i,hi,sub z.mem,z.left,z.right,z.ne⟩

theorem extract (w : Blocks ℤ b)
    (apart : ∀ i ∈ S.M, ∀ j ∈ S.M, Dyadic.idx (f i) < Dyadic.idx (f j) → K*f i < f j)
    (test : ∀ A : Series S f b K, Sparse univ A.record q l) :
    Sparse univ (w.record (occurrences S.M) (Dyadic.idx ∘ f)) q l := by
  let B := w.record (occurrences S.M) (Dyadic.idx ∘ f)
  by_cases some : ∃ x y, B x y
  case neg => exact Sparse.empty fun x y g => some ⟨x,y,g⟩
  obtain ⟨x,y,g⟩ := some
  let part := fun t => S.M.filter fun i => Dyadic.idx (f i) ∈ w.piece t
  have full (t) : (part t).Nonempty := by
    obtain ⟨i,h,e⟩ := g t
    exact ⟨i,mem_filter.mpr ⟨(mem_occurrences.mp h).1,e⟩⟩
  have gaps ⦃t u⦄ (lt : t < u) (i) (hi : i ∈ part t) (j) (hj : j ∈ part u) :
      K*f i < f j := by
    obtain ⟨a,b⟩ := mem_filter.mp hi
    obtain ⟨c,d⟩ := mem_filter.mp hj
    exact apart _ a _ c (w.apart lt _ b _ d)
  let A : Series S f b K := ⟨part,fun _ => filter_subset _ _,full,gaps⟩
  refine (test A).mono ?_
  intro u v z t
  obtain ⟨i,h,e⟩ := z t
  exact ⟨i,mem_filter.mpr ⟨(mem_occurrences.mp h).1,e⟩,Sample.hit h⟩

end Series

namespace Solved

variable {P Q : Sample E → Prop}

def BandTest (Q : Sample E → Prop) (q b l : ℕ) (K : ℝ) (S : Sample E) :=
  ∃ f : Finset S.label → ℝ, (∀ i ∈ S.M, 0 < f i) ∧
    (∀ i ∈ S.M, ∀ j ∈ S.M, Dyadic.idx (f i) < Dyadic.idx (f j) → K*f i < f j) ∧
    (∀ B : Series S f b K, Sparse univ B.record q (l*levels S.n)) ∧
    ∀ U, ∀ h : U ⊆ S.M, OneBand U f → Represents Q (S.within U h)

theorem bands (next : Solved Q q) (K : ℝ) (b l : ℕ)
    (plan : ∀ S, P S → ∃ f : Finset S.label → ℝ, (∀ i ∈ S.M, 0 < f i) ∧
      (∀ B : Series S f b K, Sparse univ B.record q (l*levels S.n)) ∧
      ∀ U, ∀ h : U ⊆ S.M, OneBand U f → Represents Q (S.within U h)) :
    Solved P q := by
  obtain ⟨J,gap⟩ := pow_unbounded_of_one_lt K (by norm_num : (1:ℝ) < 2)
  have grouped : Solved (BandTest Q q b l K) q := by
    refine next.ordered (F:=ℤ) b l ?_
    intro S h
    obtain ⟨f,pos,apart,cover,leaf⟩ := h
    refine ⟨Dyadic.idx ∘ f,fun w => Series.extract w apart cover,?_⟩
    intro i _
    apply leaf (fiber S.M (Dyadic.idx ∘ f) i) (fun _ z => (mem_fiber.mp z).1)
    refine ⟨2^Dyadic.idx (f i),by positivity,?_⟩
    intro j hj
    obtain ⟨m,e⟩ := mem_fiber.mp hj
    exact Dyadic.band (pos _ m) e
  refine grouped.fixed_partition (J+1) ?_
  intro S s
  obtain ⟨f,pos,cover,leaf⟩ := plan S s
  let c := Dyadic.color J ∘ f
  refine ⟨Fin (J+1),c,(card_le_univ _).trans_eq (Fintype.card_fin _),?_⟩
  intro i _
  apply represents
  let U := fiber S.M c i
  have sub : U ⊆ S.M := fun _ z => (mem_fiber.mp z).1
  refine ⟨f,fun _ hj => pos _ (sub hj),?_,?_,?_⟩
  · intro j hj k hk lt
    exact Dyadic.gap gap.le (pos _ (sub hj)) (pos _ (sub hk))
      ((mem_fiber.mp hj).2.trans (mem_fiber.mp hk).2.symm) lt
  · intro A
    exact (cover (Series.extend (S:=S) (sub:=sub) A)).mono fun _ _ g =>
      Series.extend_record (S:=S) (sub:=sub) (A:=A) g
  · intro V h w
    exact leaf V (h.trans sub) w

end Solved

end Voronoi.Exponent.Nearest
