import Voronoi.Exponent.AngularScales
import Voronoi.Exponent.Stars

/-!
# From selected angular witnesses to a straight-line drawing

The assumptions describe the output of the finite code, order split
and continuous semialgebraic selection in §§4.1–4.2 of EXPONENT.md.
Both possible uses of a middle label, of low and high offset rank,
are included. The proof uses the actual line scores at the witnesses.
-/

namespace Voronoi.Exponent.Angular

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Active (G : ℝ → ℝ → Prop) (i : ℝ) : Prop := ∃ j, G i j ∨ G j i

structure Witness (f : Frame E) (G : ℝ → ℝ → Prop) (S : ℝ → Site E)
    (a b C ε t H r x : ℝ) : Prop where
  pos : 0 < r
  low : H ≤ C*r
  high : r ≤ C*H
  width : |x| ≤ ε*t
  off : ∀ i, i = a ∨ i = b → ‖(S i).p‖ ≤ ε*r*t
  tie : slice f (S b) r t x = slice f (S a) r t x
  strict : ∀ i, Active G i → i ≠ a → i ≠ b → slice f (S i) r t x < slice f (S a) r t x

def HeightRank (G : ℝ → ℝ → Prop) (S : ℝ → Site E) :=
  ∀ a b c d, G a b → G c d → ‖(S a).p‖ ≤ ‖(S d).p‖

structure Selection (f : Frame E) (G : ℝ → ℝ → Prop) (S : ℝ → Site E)
    (R W : ℝ → ℝ → ℝ → ℝ) (θ C ε : ℝ) : Prop where
  pt : 0 < θ
  size : 4*θ ≤ 1
  orient : ∀ a b, G a b → a < b
  near : ∀ i, Active G i → Small f (S i) ε θ
  transU : ∀ i j, Active G i → Active G j → j < i →
    ∀ t ∈ Icc (θ/4) (4*θ), f.Stable ((S i).u-(S j).u) t
  transP : ∀ i j, Active G i → Active G j → j < i →
    ∀ t ∈ Icc (θ/4) (4*θ), f.Stable ((S i).p-(S j).p) t
  order : ∀ i j, Active G i → Active G j → j < i →
    0 < inner ℝ ((S i).u-(S j).u) (f.V θ 0)
  contR : ∀ a b, G a b → ContinuousOn (R a b) (Icc (θ/2) (2*θ))
  contW : ∀ a b, G a b → ContinuousOn (W a b) (Icc (θ/2) (2*θ))
  win : ∀ a b, G a b → ∀ t ∈ Icc (θ/2) (2*θ),
    Witness f G S a b C ε t (R a b θ) (R a b t) (W a b t)

variable {f : Frame E} {G : ℝ → ℝ → Prop} {S : ℝ → Site E}
variable {R W : ℝ → ℝ → ℝ → ℝ} {C K M ε δ α θ a b c d i j t H r x : ℝ}

theorem left_active (g : G a b) : Active G a := ⟨b,Or.inl g⟩
theorem right_active (g : G a b) : Active G b := ⟨a,Or.inr g⟩

theorem Witness.wins (h : Witness f G S a b C ε t H r x)
    (hi : i = a ∨ i = b) (hj : Active G j) :
    slice f (S j) r t x ≤ slice f (S i) r t x := by
  have eq {k : ℝ} (hk : k = a ∨ k = b) : slice f (S k) r t x = slice f (S a) r t x := by
    rcases hk with rfl|rfl
    · rfl
    · exact h.tie
  rw [eq hi]
  by_cases test : j = a ∨ j = b
  · exact (eq test).le
  · push Not at test
    exact (h.strict _ hj test.1 test.2).le

namespace Selection

variable (h : Selection f G S R W θ C ε) (k : Tune C K M ε δ α)
include h

theorem time₀ : θ ∈ Icc (θ/2) (2*θ) :=
  ⟨by linarith only [h.pt], by linarith only [h.pt]⟩

theorem center (ab : G a b) :
    Witness f G S a b C ε θ (R a b θ) (R a b θ) (W a b θ) :=
  h.win _ _ ab _ h.time₀

include k

theorem small (hi : Active G i) : Small f (S i) η θ := by
  have s := h.near _ hi
  exact ⟨s.near.trans k.tiny,s.tilt.trans (mul_le_mul_of_nonneg_right k.tiny h.pt.le)⟩

theorem higher (hi : Active G i) (hj : Active G j) (ord : j < i) :
    Higher f (S i) (S j) θ :=
  ⟨h.small k hi,h.small k hj,h.transU _ _ hi hj ord,h.transP _ _ hi hj ord,
    h.order _ _ hi hj ord⟩

/-- Either endpoint of the second edge can be the middle line. -/
theorem middle (ab : G a b) (ij : G i j) (hc : c = i ∨ c = j)
    (ac : a < c) (cb : c < b) (off : ‖(S c).p‖ ≤ η*R a b θ*θ) :
    R i j θ ≤ K*R a b θ := by
  have w := h.center ab
  have label : Active G c := by
    rcases hc with rfl|rfl
    · exact left_active ij
    · exact right_active ij
  have basic : ε*R a b θ*θ ≤ η*R a b θ*θ := by
    linarith only [mul_le_mul_of_nonneg_right k.tiny (mul_pos w.pos h.pt).le]
  have x : Selected f (S c) θ (R a b θ) θ (W a b θ) := by
    refine ⟨h.pt,h.size,h.time₀,w.pos,h.small k label,off,
      w.width.trans (mul_le_mul_of_nonneg_right k.tiny h.pt.le)⟩
  have win := w.strict c label ac.ne' cb.ne
  have wb := win.trans_eq w.tie.symm
  have a₀ := left_active ab
  have b₀ := right_active ab
  have smaller := middle_height x (h.higher k label a₀ ac) (h.higher k b₀ label cb)
    ((w.off a (Or.inl rfl)).trans basic) ((w.off b (Or.inr rfl)).trans basic)
    win wb (R i j) (W i j) (h.contR i j ij) (h.contW i j ij)
  have sel : ∀ u ∈ Icc (θ/2) (2*θ), Selected f (S c) θ (R i j u) u (W i j u) := by
    intro u hu
    have q := h.win i j ij u hu
    have pu : 0 < u := by linarith only [h.pt,hu.1]
    refine ⟨h.pt,h.size,hu,q.pos,h.small k label,?_,
      q.width.trans (mul_le_mul_of_nonneg_right k.tiny pu.le)⟩
    linarith only [q.off c hc,mul_le_mul_of_nonneg_right k.tiny (mul_pos q.pos pu).le]
  obtain ⟨u,hu,low⟩ := smaller sel fun t ht =>
    ⟨(h.win _ _ ij _ ht).wins hc a₀,(h.win _ _ ij _ ht).wins hc b₀⟩
  linarith only [(h.win _ _ ij _ hu).low,mul_lt_mul_of_pos_left low k.pc,
    mul_le_mul_of_nonneg_right k.blocking w.pos.le]

theorem blocking (ab : G a b) (ij : G i j) (hc : c = i ∨ c = j)
    (ac : a < c) (cb : c < b) (off : ‖(S c).p‖ ≤ K*(ε*θ)*R a b θ) :
    R i j θ ≤ K*R a b θ := by
  refine h.middle k ab ij hc ac cb ?_
  linarith only [off,mul_le_mul_of_nonneg_right k.small (mul_pos (h.center ab).pos h.pt).le]

theorem pair (hi : Active G i) (hj : Active G j) (ord : j < i)
    (ht : t ∈ Icc (θ/2) (2*θ)) (pH : 0 < H)
    (pi : ‖(S i).p‖ ≤ δ*(H/M)*t) (pj : ‖(S j).p‖ ≤ δ*(H/M)*t) :
    Pair f (S i) (S j) (H/M) (M*H) δ α t := by
  have large : t ∈ Icc (θ/4) (4*θ) :=
    ⟨by linarith only [ht.1,h.pt],by linarith only [ht.2,h.pt]⟩
  have pt : 0 < t := by linarith only [ht.1,h.pt]
  have near {u : ℝ} (hu : Active G u) : Small f (S u) δ t := by
    have d := h.near _ hu
    refine ⟨d.near.trans k.looser,d.tilt.trans ?_⟩
    linarith only [mul_le_mul_of_nonneg_right k.loose pt.le,
      mul_le_mul_of_nonneg_left ht.1 k.pos.le]
  refine ⟨k.box pH,pt,large.2.trans h.size,near hi,near hj,pi,pj,
    h.transU _ _ hi hj ord _ large,h.transP _ _ hi hj ord _ large,?_⟩
  apply (h.higher k hi hj ord).all h.pt h.size large
  rw [abs_zero]
  exact mul_nonneg (by norm_num [σ₀]) pt.le

theorem separated (ab : G a b) (cd : G c d) (ac : a < c) (cb : c < b)
    (bd : b < d) (hi : R c d θ ≤ K*R a b θ) (lo : R a b θ ≤ K*R c d θ) : False := by
  let H := R a b θ
  have ph : 0 < H := (h.center ab).pos
  have hh : H ≤ K*H := le_mul_of_one_le_left ph.le k.kbig
  apply no_alternation (a:=S a) (b:=S b) (c:=S c) (d:=S d) (f:=f)
    (L:=H/M) (U:=M*H) (δ:=δ) (α:=α) h.pt _ (h.contR _ _ ab)
  intro u hu
  have p := h.win _ _ ab _ hu
  have q := h.win _ _ cd _ hu
  have pu : 0 < u := by linarith only [hu.1,h.pt]
  have r := k.interior ph p.pos hh hh p.low p.high
  have s := k.interior ph q.pos lo hi q.low q.high
  have pa := (p.off _ (Or.inl rfl)).trans (k.scale ph pu r.2)
  have pb := (p.off _ (Or.inr rfl)).trans (k.scale ph pu r.2)
  have pc := (q.off _ (Or.inl rfl)).trans (k.scale ph pu s.2)
  have pd := (q.off _ (Or.inr rfl)).trans (k.scale ph pu s.2)
  have a₀ := left_active ab
  have b₀ := right_active ab
  have c₀ := left_active cd
  have d₀ := right_active cd
  have wide := mul_le_mul_of_nonneg_right k.looser pu.le
  refine ⟨h.pair k b₀ a₀ (ac.trans cb) hu ph pb pa,
    h.pair k c₀ a₀ ac hu ph pc pa,h.pair k b₀ c₀ cb hu ph pb pc,
    h.pair k d₀ b₀ bd hu ph pd pb,h.pair k d₀ c₀ (cb.trans bd) hu ph pd pc,r,?_,?_⟩
  · exact ⟨_,p.width.trans wide,p.tie,(p.strict _ c₀ ac.ne' cb.ne).trans_eq p.tie.symm,
      (p.strict _ d₀ (ac.trans (cb.trans bd)).ne' bd.ne').trans_eq p.tie.symm⟩
  · exact ⟨_,s,_,q.width.trans wide,q.tie,q.strict _ b₀ cb.ne' bd.ne,
      q.strict _ a₀ ac.ne (ac.trans (cb.trans bd)).ne⟩

theorem tests (rank : HeightRank G S) :
    HeightTests G (fun u => ‖(S u).p‖) (fun u v => R u v θ) K (ε*θ) := by
  refine ⟨k.kbig,mul_pos k.pos h.pt,rank,h.orient,?_,
    fun _ _ g => (h.center g).pos,fun _ _ _ _ _ => h.blocking k,
    fun _ _ _ _ => h.separated k⟩
  intro u v gu
  linarith only [(h.center gu).off v (Or.inr rfl)]

theorem embedding (rank : HeightRank G S) (finite : ∀ b, {x | G x b}.Finite)
    (degree : ∀ a b, G a b → ∃ x, G x b ∧ x ≠ a) : ∃ B, Drawing G B :=
  straight_drawing (h.tests k rank) finite degree

end Selection

/-- For every fixed height-variation factor there is a uniform
angular tolerance, independent of all line data, graph size or ratios
of actual directions and offsets, which makes the graph planar. -/
theorem angular_embedding (C : ℝ) (one : 1 ≤ C) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∀ (f : Frame E) (G : ℝ → ℝ → Prop) (S : ℝ → Site E) (R W : ℝ → ℝ → ℝ → ℝ) (θ : ℝ),
    Selection f G S R W θ C ε → HeightRank G S → (∀ b, {x | G x b}.Finite) →
    (∀ a b, G a b → ∃ x, G x b ∧ x ≠ a) → ∃ B, Drawing G B := by
  obtain ⟨_,_,_,_,e,pe,h⟩ := tune C one
  exact ⟨e,pe,fun ε pos small _ _ _ _ _ _ test => test.embedding (h ε pos small)⟩

end Voronoi.Exponent.Angular
