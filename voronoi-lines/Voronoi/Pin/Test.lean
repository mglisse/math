import Voronoi.Pin.Move

/-!
# The graph in separated diameter ranges
-/

namespace Voronoi.Pin

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O T X Y U V : R3} {a b d m r s c θ τ ε δ σ A B C D E H K M R ρ κ : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {f : ℕ → ℕ} {w : Finset S.label → ℝ}

theorem moving (V : Motion) (p : Cone τ θ N S) (z : Settings τ ρ c)
    (win : Window c δ θ N S S.d) {A : Series S S.d n K}
    (free : Free N θ ρ A) (pos : 1 ≤ K) (gap : 100000 ≤ ρ*K)
    (r : Fin (2*V.need) → Fin n) (mono : StrictMono r) :
    Sparse univ (fun x y => ∀ t, quiet A c θ (r t) x y) q (V.price V.need (levels S.n)) := by
  obtain ⟨a,b,pa,ab,sep,fit⟩ := A.bounds S.positive_d
  let l := fun t : Fin V.need => r ⟨2*t.val,by omega⟩
  let h := fun t : Fin V.need => r ⟨2*t.val+1,by omega⟩
  have step (t) : l t < h t := mono (Nat.lt_succ_self _)
  have next {t u} (j : t < u) : h t < l u := by
    apply mono
    change 2*t.val+1 < 2*u.val
    omega
  have pr := z.pr
  refine V.cover q (a:=fun t => ρ/2*a (l t)) (z:=fun t => 201*b (h t)) le_rfl
    (fun t => (mul_pos (half_pos pr) (pa _)).le) ?_ ?_ ?_
  · intro t
    have d := (pa (l t)).trans_le (ab _)
    linarith only [mul_le_mul_of_nonneg_right z.tiny (pa (l t)).le,pa (l t),ab (l t),ab (h t),
      sep (step t),mul_le_mul_of_nonneg_right pos d.le]
  · intro t u e
    have d := (pa (h t)).trans_le (ab _)
    linarith only [d,mul_lt_mul_of_pos_left (sep (next e)) pr,mul_le_mul_of_nonneg_right gap d.le]
  intro x y g t
  obtain ⟨j,m,e,f⟩ := g ⟨2*t.val+1,by omega⟩
  refine ⟨j,e,?_⟩
  intro u hu
  exact ⟨travel p z free (step t) (g _) m e f (fun _ k => (fit _ _ k).1) hu,
    (win.reach _ e.mem _ (e.mem_of hu)).trans (mul_le_mul_of_nonneg_left
      (fit (h t) _ m).2 (by norm_num))⟩

def Fits (S : Sample R3) (N : R3) (θ : ℝ) :=
  ∀ i ∈ S.M, ∀ x ∈ i, dist (stretch N θ (S.Q i x)) (stretch N θ 0) ≤ 201*S.d i

theorem Cone.window (p : Cone τ θ N S) (z : Settings τ ρ c) (small : 402*θ ≤ δ*c)
    (fit : Fits S N θ) : Window c δ θ N S S.d := by
  refine ⟨p.pt,p.cap,small,fun _ m _ h => p.close m h,fun _ _ _ l => p.turn l,
    fun _ _ _ l => (mul_le_mul_of_nonneg_right z.angle p.pt.le).trans (p.angle l),
    p.length,fun _ _ => le_rfl,fun _ m _ h => (p.radius m h (fit _ m _ h)).1,?_⟩
  intro j hj x hx
  have e := (p.radius hj hx (fit _ hj _ hx)).2
  linarith only [e,mul_pos p.pt (S.positive_d _ hj)]

def stage (A : Series S S.d n K) (c θ : ℝ) (b : Bool) (t : Fin n) (x y : S.label) :=
  ∃ i ∈ A.part t, S.Hit i x y ∧ decide (Room S S.d c θ i x y) = b

theorem diameter_test (V : Motion) (P : Angles) (z : Settings τ ρ c) :
    ∃ (K : ℝ) (n : ℕ) (f : ℕ → ℕ), Slow f ∧ 1 ≤ K ∧ 100000 ≤ ρ*K ∧
    ∀ q S N θ, Cone τ θ N S → 402*θ ≤ (P.atQ 0).δ*c → Fits S N θ →
      ∀ A : Series S S.d n K, Free N θ ρ A → Sparse univ A.record q (f (levels S.n)) := by
  obtain ⟨R,n,f,s,t⟩ := window_test V P z.pc z.cap
  let m := 2*V.need+n
  let b := 2*m+1
  let K := max (max 1 R) (100000/ρ)
  have pos : 1 ≤ K := le_max_of_le_left (le_max_left _ _)
  have gap : 100000 ≤ ρ*K := by
    rw [mul_comm,← div_le_iff₀ z.pr]
    exact le_max_right _ _
  refine ⟨K,b,_,(Slow.const (2^b)).mul ((V.slow V.need).add s),pos,gap,?_⟩
  intro q S N θ p sm fit A free
  have w := p.window z sm fit
  have len : Fintype.card Bool * m < b := by simp [b]
  rw [show 2^b = Fintype.card Bool ^ b by simp]
  refine Sparse.steps (stage A c θ) len ?_ ?_
  · intro x y g v
    obtain ⟨i,h,e⟩ := g v
    exact ⟨_,i,h,e,rfl⟩
  intro tag r
  cases tag
  · let h := fun t : Fin (2*V.need) => Count.tail r (Fin.castAdd n t)
    have mono : StrictMono h := fun _ _ e => (Count.tail r).strictMono (show
      Fin.castAdd n _ < Fin.castAdd n _ from e)
    refine ((moving V p z w free pos gap h mono).grow (Nat.le_add_right _ _)).mono ?_
    intro x y g v
    obtain ⟨i,m,e,d⟩ := g.2 (Fin.castAdd n v).succ
    exact ⟨i,m,e,of_decide_eq_false d⟩
  let h := fun t : Fin n => Count.tail r (Fin.natAdd (2*V.need) t)
  have mono : StrictMono h := fun _ _ e =>
    (Count.tail r).strictMono (Nat.add_lt_add_left e _)
  let Y := (A.select (OrderEmbedding.ofStrictMono h mono)).take le_rfl
    (le_max_of_le_left (le_max_right 1 R) : R ≤ K)
  refine ((t q S S.d N θ w Y).grow (Nat.le_add_left _ _)).mono ?_
  intro x y g v
  obtain ⟨i,m,e,d⟩ := g.2 (Fin.natAdd (2*V.need) v).succ
  exact ⟨i,m,e,of_decide_eq_true d⟩

end
end Voronoi.Pin
