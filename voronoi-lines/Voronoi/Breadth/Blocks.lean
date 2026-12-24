import Voronoi.Breadth.Pinned
import Voronoi.Ribbon.Blocks

/-!
# One step for the offsets, then blocks of increasing effective diameters
-/

namespace Voronoi.Breadth

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {φ : Scale}
variable {tag : Keys S n} {val : Value S} {z z' : S.label}
open Ribbon (Edges Rows)
variable {m l₀' : ℕ}

def Trial (c ε η J : ℝ) (n m : ℕ) (f : ℕ → ℕ) :=
  ∀ q (S : Sample R3 χ) w (tag : Keys S n) val φ s F, Course S c ε η J w tag val φ →
    Ready S φ ε η J s w F (m+1) → Sparse univ F q (f (levels S.n))

abbrev steps (V : Motion χ) (m : ℕ) := V.need*(m+1)+2

def price (V : Motion χ) (f : ℕ → ℕ) := fun h => V.price V.need h+V.need*f h

theorem price_at {j₀ : ℕ} (V : Motion χ) (pv : Agreement.Bound j₀ (V.price V.need))
    (p : Agreement.Bound j₀ f) : Agreement.Bound j₀ (price V f) :=
  pv.add ((Agreement.Bound.const V.need).mul p)

theorem price_slow (V : Motion χ) (p : Slow f) : Slow (price V f) :=
  (V.slow V.need).add ((Slow.const V.need).mul p)

/-- A common decomposition for ordinary and enlarged diameters.
The first step supplies a small observation on each edge. Later, when
one station is close to the origin, the caller provides a certificate
Q using that observation. -/
theorem breakupAlong (V : Motion χ) (q : ℕ) (ep : 0 < ε) (et : ε ≤ 1) (big : 20100 ≤ K)
    (jump : 40200 ≤ ε*K) (pw : ∀ i ∈ S.M, 0 < w i)
    (size : ∀ i ∈ S.M, ∀ x ∈ i, ‖S.Q i x‖ ≤ 201*w i)
    (A : Series S w (steps V m) K)
    (G : Finset S.label → Finset S.label → Prop)
    (ordered : ∀ ⦃t u⦄, t < u → ∀ i ∈ A.part t, ∀ j ∈ A.part u, G i j)
    (Q : ℝ → Finset S.label → S.label → S.label → S.label → Prop)
    (make : ∀ s i x y z j, S.Hit i x y → (z = x ∨ z = y) → ‖S.Q i z‖ ≤ s/2 → s ≤ ε*w i →
      S.Hit j x y → 20100*w j ≤ s → j ∈ A.part 0 →
      (∀ k ∈ A.part 0, G k i) → Q s i x y z)
    (test : ∀ s (U : Fin (m+1) → Finset (Finset S.label)) F, (∀ t, U t ⊆ S.M) →
      (∀ ⦃t u⦄, t < u → ∀ i ∈ U t, ∀ j ∈ U u, G i j) →
      (∀ x y, F x y → ∀ t, ∃ i ∈ U t, ∃ z, Q s i x y z) →
      Sparse univ F q (f (levels S.n))) :
    Sparse univ A.record q (price V f (levels S.n)) := by
  let r := fun u t => (Ribbon.index V.need m u t).succ
  have same (u) : StrictMono (r u) := fun _ _ e => Fin.succ_lt_succ_iff.mpr (Ribbon.same u e)
  obtain ⟨l,b,pos,ok,gap,spot⟩ := A.bounds pw
  let low := fun u => ε*l (r u 0)
  let high := fun u => 201*b (r u (Fin.last m))
  let G := fun u x y => A.record x y ∧ ∀ t, ∃ i ∈ A.part (r u t),
    ∃ z, Q (low u) i x y z
  have order (t u) (e : t ≤ u) : l t ≤ l u ∧ b t ≤ b u := by
    rcases eq_or_lt_of_le e with e|e
    · subst u; exact ⟨le_rfl,le_rfl⟩
    have d := (pos t).trans_le (ok _)
    constructor <;> linarith only [gap e,ok t,ok u,mul_le_mul_of_nonneg_right big d.le,d]
  have moving : Sparse univ (LiftedSlice.Moves S (fun u => low u/2) high) q (V.price V.need (levels S.n)) := by
    refine V.cover q le_rfl (fun u => half_pos (mul_pos ep (pos _)) |>.le) ?_ ?_ (fun _ _ h => h)
    · intro u
      have z := (order _ _ ((same u).monotone (Fin.zero_le (Fin.last m)))).2
      unfold high
      linarith only [z,pos (r u 0),ok (r u 0),
        mul_le_mul_of_nonneg_right et (pos (r u 0)).le]
    intro t u e
    have lt : r t (Fin.last m) < r u 0 :=
      Fin.succ_lt_succ_iff.mpr (Ribbon.later e _ _)
    have b₀ := (pos (r t (Fin.last m))).trans_le (ok _)
    unfold high
    linarith only [mul_lt_mul_of_pos_left (gap lt) ep,mul_le_mul_of_nonneg_right jump b₀.le]
  have stay : Sparse univ (fun x y => ∃ u, G u x y) q (V.need*f (levels S.n)) := by
    refine Sparse.finite G (by simp) (fun _ _ e => e) ?_
    intro u
    exact test (low u) (fun t => A.part (r u t)) _ (fun _ => A.sub _)
      (fun _ _ lt => ordered (same u lt)) (fun _ _ h => h.2)
  refine (moving.union stay).mono ?_
  intro x y g
  by_cases e : ∃ u, G u x y
  · exact Or.inr e
  left
  intro u
  have fail : ¬∀ t, ∃ i ∈ A.part (r u t), ∃ z, Q (low u) i x y z :=
    fun h => e ⟨u,g,h⟩
  push Not at fail
  obtain ⟨t,tiny⟩ := fail
  obtain ⟨i,m₀,d⟩ := g (r u t)
  obtain ⟨j,l₀,a⟩ := g 0
  have lo : 20100*w j ≤ low u := by
    have lt : 0 < r u 0 := Fin.succ_pos _
    have b₀ := (pos 0).trans_le (ok _)
    unfold low
    linarith only [mul_lt_mul_of_pos_left (gap lt) ep,
      mul_le_mul_of_nonneg_right jump b₀.le,(spot _ _ l₀).2,b₀]
  have small : low u ≤ ε*w i := mul_le_mul_of_nonneg_left
    ((order _ _ ((same u).monotone (Fin.zero_le t))).1.trans (spot _ _ m₀).1) ep.le
  refine ⟨i,d,?_⟩
  intro v hv
  refine ⟨?_,(size _ d.mem _ (d.mem_of hv)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  · by_contra! h
    exact tiny _ m₀ v (make _ _ _ _ _ _ d hv h.le small a lo l₀
      (fun _ b => ordered (Fin.succ_pos _) _ b _ m₀))
  exact (spot _ _ m₀).2.trans (order _ _ ((same u).monotone (Fin.le_last t))).2

theorem breakup (V : Motion χ) (q : ℕ) (ep : 0 < ε) (et : ε ≤ 1) (big : 20100 ≤ K)
    (jump : 40200 ≤ ε*K) (pw : ∀ i ∈ S.M, 0 < w i)
    (size : ∀ i ∈ S.M, ∀ x ∈ i, ‖S.Q i x‖ ≤ 201*w i)
    (Q : ℝ → Finset S.label → S.label → S.label → S.label → Prop)
    (make : ∀ s i x y z j, S.Hit i x y → (z = x ∨ z = y) → ‖S.Q i z‖ ≤ s/2 → s ≤ ε*w i →
      S.Hit j x y → 20100*w j ≤ s → Q s i x y z)
    (test : ∀ s (U : Fin (m+1) → Finset (Finset S.label)) F, (∀ t, U t ⊆ S.M) →
      (∀ ⦃t u⦄, t < u → ∀ i ∈ U t, ∀ j ∈ U u, K*w i < w j) →
      (∀ x y, F x y → ∀ t, ∃ i ∈ U t, ∃ z, Q s i x y z) →
      Sparse univ F q (f (levels S.n)))
    (A : Series S w (steps V m) K) :
    Sparse univ A.record q (price V f (levels S.n)) := by
  exact breakupAlong V q ep et big jump pw size A (fun i j => K*w i < w j) A.gaps Q
    (fun s i x y z j a b d g l r _ _ => make s i x y z j a b d g l r) test

theorem blocks (V : Motion χ) (q : ℕ) (test : Trial (χ:=χ) c ε η J n m f)
    (p : Course S c ε η J w tag val φ) (strong : 20100 ≤ η*K)
    (size : ∀ i ∈ S.M, ∀ x ∈ i, dist (φ (S.Q i x)) (φ 0) ≤ 201*w i)
    (A : Series S w (steps V m) K) :
    Sparse univ A.record q (price V f (levels S.n)) := by
  have ep := p.setup.pe
  have pk : 0 < K := pos_of_mul_pos_right (by linarith only [strong] : 0 < η*K) p.setup.ph.le
  have big : 20100 ≤ K := by
    linarith only [strong,mul_le_mul_of_nonneg_right p.setup.hc pk.le]
  have jump : 40200 ≤ ε*K := by
    linarith only [strong,mul_le_mul_of_nonneg_right p.setup.mesh pk.le]
  refine breakup V q ep (p.setup.ec.trans p.setup.cap) big jump (fun _ m => p.pos m)
    (fun _ m _ h => (p.small _ _).trans (size _ m _ h)) (fun s i => Tied S φ ε s (w i) i) ?_ ?_ A
  · intro s i x y z j d hv h small a lo
    have l := p.pos a.mem
    have near (v) (hz : v = x ∨ v = y) : 100*dist (φ (S.Q j v)) (φ 0) ≤ s := by
      linarith only [size _ a.mem _ (a.mem_of hz),lo]
    have off (v) (hz : v = x ∨ v = y) : ‖(S.L v).p‖ ≤ s := by
      refine ((S.L v).sizes (S.X j)).1.trans ((p.small j v).trans ?_)
      linarith only [l,lo,near v hz]
    refine ⟨⟨d,hv,by linarith only [h,lo,l],off,small⟩,?_⟩
    refine (dist_triangle _ (φ (S.Q j z)) _).trans ?_
    rw [p.metric.along _ d.mem _ a.mem _ (d.mem_of hv) (a.mem_of hv),dist_eq_norm]
    linarith only [h,lo,l,near z hv,p.small j z,norm_sub_le (S.Q i z) (S.Q j z)]
  intro s U F sub gap cover
  refine test q S w tag val φ s _ p ⟨U,?_,cover⟩
  intro t v e i a j d
  right
  have pos := p.pos (sub t a)
  linarith only [pos,mul_le_mul_of_nonneg_right strong pos.le,
    mul_lt_mul_of_pos_left (gap e _ a _ d) p.setup.ph]

end
end Voronoi.Breadth
