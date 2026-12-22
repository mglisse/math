import Voronoi.Ribbon.Blocks

/-!
# Selecting a block on which one contact stays close
-/

namespace Voronoi.Ribbon

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O T X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {f : ℕ → ℕ} {w : Finset S.label → ℝ}

theorem blocks (V : Motion χ) (q : ℕ) (w₀ : SiteData P S c ε M h θ)
    {A : Series S S.d (V.need*((P.atQ 0).b+1)+1) K} (a : Ahead A ε M)
    (big : 20100 ≤ K) (strong : 20100 ≤ tol ε*K) (p : Row P S A F) :
    Sparse univ F q (V.price V.need (levels S.n)+V.need*P.labels (levels S.n)) := by
  let m := (P.atQ 0).b
  let r := index V.need m
  obtain ⟨l,b,pos,ok,gap,spot⟩ := A.bounds S.positive_d
  let low := fun u => tol ε*l (r u 0)
  let high := fun u => 201*b (r u (Fin.last m))
  let G := fun u x y => F x y ∧ ∀ t, ∃ i ∈ A.part (r u t),
    Spot S i x y ∧ ∃ z ∈ i, ‖S.Q i z‖ ≤ low u
  have monotone {i j} (le : i ≤ j) : l i ≤ b j := by
    rcases eq_or_lt_of_le le with e|e
    · exact e.symm ▸ ok i
    have pb := (pos i).trans_le (ok i)
    linarith only [gap e,ok i,ok j,pb,mul_le_mul_of_nonneg_right big pb.le]
  have reduced (u) : low u ≤ l (r u 0) := mul_le_of_le_one_left (pos _).le
    (by linarith only [w₀.tune.tiny])
  have moving : Sparse univ (LiftedSlice.Moves S low high) q (V.price V.need (levels S.n)) := by
    refine V.cover q le_rfl (fun u => (mul_pos w₀.tune.pos (pos _)).le) ?_ ?_ (fun _ _ h => h)
    · intro u
      refine (reduced _).trans ?_
      have z := monotone ((same (m:=m) u).monotone (Fin.zero_le (Fin.last m)))
      unfold high r
      linarith only [z,pos (index V.need m u 0)]
    intro t u e
    have b₀ := (pos (r t (Fin.last m))).trans_le (ok _)
    unfold high
    linarith only [mul_lt_mul_of_pos_left (gap (later e (Fin.last m) 0)) w₀.tune.pos,
      mul_le_mul_of_nonneg_right strong b₀.le]
  have stay : Sparse univ (fun x y => ∃ u, G u x y) q (V.need*P.labels (levels S.n)) := by
    refine Sparse.finite G (by simp) (fun _ _ e => e) ?_
    intro u
    refine close_list q w₀ a (r u) (same u) (d:=low u) ?_ p
    intro t i m₀
    apply mul_le_mul_of_nonneg_left _ w₀.tune.pos.le
    rcases eq_or_lt_of_le (Fin.zero_le t) with e|e
    · subst t
      exact (spot _ _ m₀).1
    have pb := (pos (r u 0)).trans_le (ok _)
    linarith only [ok (r u 0),pb,mul_le_mul_of_nonneg_right big pb.le,
      gap (same u e),(spot _ _ m₀).1]
  refine (moving.union stay).mono ?_
  intro x y g
  by_cases e : ∃ u, G u x y
  · exact Or.inr e
  left
  intro u
  have fail : ¬∀ t, ∃ i ∈ A.part (r u t),
      Spot S i x y ∧ ∃ z ∈ i, ‖S.Q i z‖ ≤ low u := fun h => e ⟨u,g,h⟩
  push Not at fail
  obtain ⟨t,tiny⟩ := fail
  obtain ⟨i,m₀,d⟩ := p.spot g (r u t)
  refine ⟨i,d.pair,?_⟩
  intro v hv
  have k := d.pair.mem_of hv
  refine ⟨(tiny _ m₀ d v k).le,(d.size v k).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  rcases eq_or_lt_of_le (Fin.le_last t) with f|f
  · subst t
    exact (spot _ _ m₀).2
  have pb := (pos (r u t)).trans_le (ok _)
  linarith only [gap (same u f),ok (r u (Fin.last m)),(spot _ _ m₀).2,pb,
    mul_le_mul_of_nonneg_right big pb.le]

end
end Voronoi.Ribbon

