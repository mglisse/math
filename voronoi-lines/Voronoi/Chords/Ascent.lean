import Voronoi.Chords.Rebase

/-!
# The angular test on a cluster with comparable offset lengths
-/

namespace Voronoi.Chords

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle Copies
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N T X Y U V W O : R3} {a b d m r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}

variable {W₀ : Table S n} {w₀ : S.label}

theorem chord (p : Reserved S F W₀ c δ B A K R) (small : c ≤ 1/4) (e : F x y)
    (b : Stable S F c H (S.L x).p) (f : F u v)
    (top : ∀ ⦃j k⦄, F j k → slope S j k ≤ slope S u v)
    (j : F z w₀) (t : Fin n) (r : 804*H ≤ δ*(c/2)^2*S.d (W₀ t z w₀)) :
    Chord (S.inUnits (S.L x).p one_pos) (c/2) (slope S u v) (2*H) (W₀ t z w₀) z w₀ := by
  obtain ⟨l,h⟩ := b.bound j
  refine ⟨(p.translated_mixed e j t).toVisit,mul_pos (by norm_num) b.ph,l,h,b.apart small j,
    ?_,top j,?_⟩
  · rw [moved_d]
    have a : δ*(c/2)^2 ≤ 1 := (mul_le_of_le_one_left (sq_nonneg _) p.capδ).trans
      (pow_le_one₀ (half_pos b.pc).le (by linarith only [small]))
    linarith only [r,mul_le_mul_of_nonneg_right a (p.mixed j t).pd.le,b.ph]
  linarith only [p.narrow₂ f,mul_le_mul_of_nonneg_right p.capδ (half_pos b.pc).le,b.pc]

theorem ready (p : Reserved S F W₀ c δ B A K R) (hi : Above S F W₀ c)
    (b : Band (S:=S) F (width S) H) (f : F u v) (j : F x y) (O : R3) (t : Fin n) :
    Fine (S.inUnits O one_pos) (c/2) (slope S u v) (2*H) (W₀ t x y) := by
  have a := hi f j t
  unfold High at a
  have pos := p.bound.pc
  rw [Fine,turnCost,moved_d]
  field_simp
  linarith only [a,mul_le_mul_of_nonneg_left (b f).1 (sq_nonneg c),
    mul_pos (pow_pos pos 2) (p.mixed f t).pw]

theorem ascent (P : Angles χ) (q : ℕ) {W₀ : Table S ((P.atQ 0).b+2)}
    (p : Reserved S F W₀ c (P.atQ 0).δ B A K R) (hi : Above S F W₀ c)
    (small : c ≤ 1/4) (rise : Rise (c/2) (P.atQ 0).δ (P.atQ 0).K R)
    (e : F x y) (b : Band (S:=S) F (width S) H) (box : Cluster S F c H (S.L x).p)
    (ratio : ∀ ⦃u v⦄, F u v → ∀ t, 804*H ≤ (P.atQ 0).δ*(c/2)^2*S.d (W₀ t u v)) :
    Sparse univ F q (P.labels (levels S.n)) := by
  obtain ⟨u,v,f,h⟩ := top (S:=S) ⟨_,_,e⟩ (slope S)
  have st := stable p hi 0 e b box
  have a := p.shift e
  have g : Fixed (c/2) (slope S u v) (2*H) a.steps := by
    refine ⟨fun t j => chord p small e st f h j.property t (ratio j.property t),
      fun t j => ready p hi b f j.property _ t,?_,fun i j => st.meet i.property j.property⟩
    intro t j
    change 402*(2*H) ≤ _ * (S.inUnits (S.L x).p one_pos).d (W₀ t j.val.1 j.val.2)
    rw [moved_d]
    linarith only [ratio j.property t]
  exact Fixed.test_graph (S:=S.inUnits (S.L x).p one_pos) (F:=F) (z:=a.steps) P q g rise

theorem above_band (P : Angles χ) {W₀ : Table S ((P.atQ 0).b+2)}
    (p : Reserved S F W₀ c (P.atQ 0).δ B A K R) (hi : Above S F W₀ c)
    (small : c ≤ 1/4) (rise : Rise (c/2) (P.atQ 0).δ (P.atQ 0).K R)
    (left : ∀ x y, π₀ (name x y) = x)
    (pack : Spatial.Packing (R3 × R3) (20000/c+1) n)
    (f : F u v) (b : Band (S:=S) F (width S) (width S u v)) :
    Price π₀ name F (density (P.labels (levels S.n))*(2*(n*2))) := by
  have pos := (p.mixed f 0).pw
  refine group_ends (S:=S) p.bound.pc left pack pos (fun _ _ h => (b h).1) ?_
  rintro G sub ⟨x,y,h⟩ near
  have l : Band (S:=S) G (width S) (width S u v) := fun _ _ g => b (sub g)
  have a : Cluster S G c (width S u v) (S.L x).p :=
    ⟨p.bound.pc,p.bound.cap,pos,fun _ _ g => (l g).1,near,_,_,h,rfl⟩
  exact Price.sparse (ascent P (levels S.n) (p.sub sub)
    (fun _ _ _ _ i j => hi (sub i) (sub j)) small rise h l a
    (fun _ _ g t => (p.short f (sub g) t).2.2.2)) S.rank_size

end
end Voronoi.Chords
