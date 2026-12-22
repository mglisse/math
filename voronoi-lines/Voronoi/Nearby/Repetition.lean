import Voronoi.Nearby.Range

/-!
# Repeated pairs at separated center distances
-/

namespace Voronoi.Nearby

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α β ι κ : Type} {n m k b q : ℕ}
variable {f g : ℕ → ℕ} {S : Sample R3 χ} {G : TestGraph S q} {N : R3}
variable {K H ξ C c η δ M R : ℝ} {D : ℕ}
variable {τ ε B D₀ : ℝ} {u v X Y U V : R3} {i j : Finset S.label} {x y : S.label}
variable {A J c₁ c₂ ρ ζ γ θ : ℝ} {a s l : Finset S.label}
variable {P : Angles χ} {F : Finset (Finset S.label)}

def stepSize (K M : ℝ) := max (2*K) (2*M)

namespace Tuning
variable (p : Tuning P A H B K c M γ ρ)
include p

theorem advance (t : Tracked A H γ ρ c S) (hi : i ∈ S.M) (hj : j ∈ S.M)
    (gap : stepSize K M * centerLength S i < centerLength S j) :
    M*S.d i < S.d j := by
  exact p.growth t.1 t.2 hi hj ((mul_le_mul_of_nonneg_right
    (le_max_right _ _) (t.1.good _ hi).length.le).trans gap.le)

theorem later {E : S.label → S.label → Prop}
    (test : HeightTest (χ:=χ) (spanC B) H K γ n f)
    (t : Tracked A H γ ρ c S) (D : Series S (centerLength S) b (stepSize K M))
    (many : n+2 ≤ b) (recurs : ∀ ⦃x y⦄, E x y → D.record x y)
    (tiny : ∀ ⦃x y⦄, E x y → Tiny S ρ x ∨ Tiny S ρ y) :
    Sparse univ E q (f (levels S.n)) := by
  by_cases ne : ∃ x y, E x y
  case neg => exact Sparse.empty fun x y g => ne ⟨x,y,g⟩
  obtain ⟨U,sub,full,base,W,r⟩ := reserve (δ:=ρ) t.1.sm.1 D many (by
    intro i hi j hj gap
    linarith only [mul_le_mul_of_nonneg_left (p.advance t hi hj gap).le p.pos.le,
      mul_le_mul_of_nonneg_right p.jump (S.positive_d i hi).le,S.positive_d i hi])
    ne recurs (fun i x => ‖S.Q i x‖ ≤ ρ*S.d i) (by
      intro x y g i h
      exact (tiny g).imp (fun a => a _ h.mem h.left) (fun a => a _ h.mem h.right))
  let T := S.within U sub
  have v := t.sub sub
  obtain ⟨N,z,near⟩ := p.axis v.1.toWindow full (v.tight base)
  have gaps (i j) (hi : i ∈ U) (hj : j ∈ U)
      (g : stepSize K M * centerLength S i < centerLength S j) : K*T.Z N i < T.Z N j := by
    have e := (mul_le_mul_of_nonneg_right (le_max_left _ _) (t.1.good _ (sub hi)).length.le).trans_lt g
    change 2*K*‖T.X i‖ < ‖T.X j‖ at e
    have a := mul_le_mul_of_nonneg_left (level_le z i) p.pk.le
    have u : ‖T.X j‖ ≤ 2*T.Z N j := level_hi v.1.toWindow p.big p.high z hj
    linarith only [e,a,u]
  let Z : Series T (T.Z N) n K :=
    ⟨fun u => W.part u.castSucc,fun _ => W.sub _,fun _ => W.full _,
    fun _ _ lt i hi j hj => gaps i j (W.sub _ hi) (W.sub _ hj)
      (W.gaps (Fin.castSucc_lt_castSucc_iff.mpr lt) i hi j hj)⟩
  exact (test q T v.1.sm v.1.foot N c z near p.tiny Z).mono fun _ _ g u => r g u.castSucc

theorem repeated (V : Motion χ) (test : HeightTest (χ:=χ) (spanC B) H K γ n f)
    (t : Tracked A H γ ρ c S) (a : Classified ρ S)
    (D : Series S (centerLength S) (V.need+(n+2)) (stepSize K M)) :
    Sparse univ D.record q (V.price V.need (levels S.n) + f (levels S.n)) := by
  have small : Sparse univ (fun x y => (Tiny S ρ x ∨ Tiny S ρ y) ∧ D.record x y)
      q (f (levels S.n)) :=
    p.later test t D (Nat.le_add_left _ _) (fun _ _ g => g.2) (fun _ _ g => g.1)
  let W : Series S S.d (V.need+(n+2)) M :=
    ⟨D.part,D.sub,D.full,fun _ _ lt _ hi _ hj =>
      p.advance t (D.sub _ hi) (D.sub _ hj) (D.gaps lt _ hi _ hj)⟩
  have both : Sparse univ (fun x y => (Huge S ρ x ∧ Huge S ρ y) ∧ D.record x y) q
      (V.price V.need (levels S.n)) := by
    refine (W.take (Nat.le_add_right V.need _) le_rfl).progress_with (V.test q) le_rfl
      p.pos (by norm_num : (0:ℝ) < 201) (by linarith only [p.low]) (by linarith only [p.jump]) ?_
    intro x y g u
    obtain ⟨i,hi,h⟩ := g.2 (Fin.castAdd (n+2) u)
    refine ⟨i,hi,h,?_⟩
    intro z hz
    have d : Huge S ρ z :=
      hz.elim (fun e => e.symm ▸ g.1.1) (fun e => e.symm ▸ g.1.2)
    exact ⟨d i h.mem (h.mem_of hz),t.1.sm.1 i h.mem z (h.mem_of hz)⟩
  refine (both.union small).mono ?_
  intro x y g
  rcases a x with h|h
  · exact .inr ⟨.inl h,g⟩
  rcases a y with k|k
  · exact .inr ⟨.inr k,g⟩
  exact .inl ⟨⟨h,k⟩,g⟩

theorem tracked (V : Motion χ)
    (leaf : Feasible (χ:=χ) 0 (fun _ => HeightBand (spanC B) H c γ)) :
    Feasible (χ:=χ) 0 (fun _ => Tracked A H γ ρ c) := by
  obtain ⟨n,f,slow,test⟩ := p.height V
  refine Feasible.classify ρ ?_ (fun _ _ t _ h => t.sub h)
  refine (p.single_range leaf).bands (stepSize K M) (V.need+(n+2))
    ((V.slow V.need).add slow) ?_
  rintro q S ⟨t,a⟩
  exact ⟨centerLength S,fun _ hi => (t.1.good _ hi).length,p.repeated V test t a,
    fun _ sub band => represents ⟨t.sub sub,band⟩⟩

end Tuning

end
end Voronoi.Nearby
