import Voronoi.Bundle.Window

/-!
# The graph in separated ranges of stretched diameter
-/

namespace Voronoi.Bundle

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N T X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {f : ℕ → ℕ} {w : Finset S.label → ℝ}

theorem window_test (V : Motion χ) (P : Angles χ) (a : 0 < c) (b : c ≤ 1) :
    ∃ (K : ℝ) (n : ℕ) (f : ℕ → ℕ), Slow f ∧ ∀ q (S : Sample R3 χ) w N θ,
      Window c (P.atQ 0).δ θ N S w →
      ∀ A : Series S w n K, Sparse univ (broad A c θ) q (f (levels S.n)) := by
  let p := P.atQ 0
  obtain ⟨R,r₀⟩ := fall a p.pos (by linarith only [p.large] : 0 < p.K)
  obtain ⟨K,d₀⟩ := spacing_exists a b R
  obtain ⟨k₀,z,sz⟩ := mesh R3 1 (half_pos p.pos)
  have cp := cone_pos (div_pos (by norm_num : (0:ℝ) < 16) a)
  obtain ⟨m,cut⟩ := tags (by positivity : 0 < c/(4*cone (16/c)))
  let α := Fin k₀ × Fin m
  let l := Fintype.card (Keys α)
  let n := length V P l
  refine ⟨K,n+2,_,slow V P l n,?_⟩
  intro q S w N θ e A
  obtain ⟨f,g⟩ := cut θ e.pt
  obtain ⟨B,pb,off,late⟩ := e.offsets A
  let E := 500*θ*B
  let code := fun i y => (z (view S i), f ((S.L y).u-N))
  let L : Choice S α := fun r i x y => Thin S c θ E i x y ∧
    Restricted S c θ E i ∧ c*w i ≤ S.d i ∧ code i y = r
  suffices d : Rule P A c R L (broad A c θ) by exact d.count V q le_rfl
  refine ⟨a,b,r₀.one,d₀.high,d₀.jump,fun _ h => e.pos h,e.width,?_,?_,?_,?_⟩
  · intro t x y z₀
    obtain ⟨i,m₀,hit,room⟩ := z₀ (innerStep t)
    refine ⟨i,m₀,?_⟩
    have r : A.record x y := by
      intro t
      obtain ⟨j,h,e,_⟩ := z₀ t
      exact ⟨j,h,e⟩
    have swap : ∀ ⦃u v⦄, A.record u v → A.record v u := by
      intro u v k₁ t₁
      obtain ⟨j,h₁,h₂⟩ := k₁ t₁
      exact ⟨j,h₁,h₂.symm⟩
    have grow := late t i m₀
    have sum := e.far d₀ pb grow hit (off r) (off (swap r)) room
    refine admit a b (e.width i hit.mem) (e.reach i hit.mem) hit r swap
      sum ?_
    intro u v k l₁ width low high
    obtain ⟨u₁,v₁⟩ := e.mixed d₀ pb grow l₁ (off k) (off (swap k)) width low high
    exact ⟨_,u₁,v₁,width,rfl⟩
  · rintro _ i x y ⟨_,_,m₀,_⟩
    exact m₀
  · rintro k i x y ⟨s,_,_,l₀⟩ j u v ⟨t,_,_,r⟩
    exact (sz _ _ s.unit.le t.unit.le (congrArg Prod.fst (l₀.trans r.symm))).le
  intro q G Z k T
  have u₀ : Changing c θ E Z := by
    refine ⟨fun t e => (T t e).1,fun t e => (T t e).2.1,e.small,?_⟩
    intro v r
    let j : Fin (p.b+2) := 0
    have k₁ := (T j v).1
    have k₂ := (T j r).1
    have l₀ := congrArg Prod.snd ((T j v).2.2.2.trans (T j r).2.2.2.symm)
    have u := g _ _ (e.facing _ k₁.mem _ k₁.hit.right) (e.facing _ k₂.mem _ k₂.hit.right) l₀
    rw [sub_sub_sub_cancel_right,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at u
    unfold alike
    linarith only [u]
  exact u₀.test_graph P q r₀

end
end Voronoi.Bundle
