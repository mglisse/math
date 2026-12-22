import Voronoi.Breadth.Blocks
import Voronoi.Ribbon.Stack

/-!
# Inside a group with small actual diameters, order by radius band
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
open Ribbon (Schedule Cover bounded_colors)
variable {m l₀' : ℕ}

theorem radius (t : Trial (χ:=χ) c ε η J n m f) (p : Course S c ε η J w tag val φ)
    (small : ∀ i ∈ S.M, s ≤ ε*w i)
    (size : ∀ i ∈ S.M, ∀ x ∈ i, dist (φ (S.Q i x)) (φ 0) ≤ s) :
    Schedule S (m+1) (Orders.density (f (levels S.n))) := by
  let r := Timeline.index (S.M.image (Guard.band S)) ∘ Guard.band S
  have g := Timeline.index_strict (S.M.image (Guard.band S))
  refine ⟨r,fun _ l _ a => g.injOn (mem_image_of_mem _ l) (mem_image_of_mem _ a),
    Orders.scalar S.rank_size ?_⟩
  intro b
  let U := fun k => S.M.filter fun i => r i ∈ b.piece k
  refine t _ S w tag val φ s _ p ⟨U,?_,?_⟩
  · intro j k e i hi l hl
    obtain ⟨a,d⟩ := mem_filter.mp hi
    obtain ⟨v,u⟩ := mem_filter.mp hl
    left
    exact p.bands _ a _ v ((g.lt_iff_lt (mem_image_of_mem _ a)
      (mem_image_of_mem _ v)).mp (b.apart e _ d _ u))
  intro x y h k
  obtain ⟨i,l,a⟩ := h k
  have hit : S.Hit i x y := Sample.hit l
  refine ⟨i,mem_filter.mpr ⟨hit.mem,a⟩,x,⟨hit,.inl rfl,
    (p.small i x).trans (size _ hit.mem _ hit.left),?_,small _ hit.mem⟩,size _ hit.mem _ hit.left⟩
  exact fun z e => ((S.L z).sizes (S.X i)).1.trans
    ((p.small i z).trans (size _ hit.mem _ (hit.mem_of e)))

theorem translated (t : Trial (χ:=χ) c ε η J n m f) (p : Course S c ε η J w tag val φ)
    (small : ∀ i ∈ S.M, s ≤ ε*w i)
    (size : ∀ i ∈ S.M, ∀ x ∈ i, dist (φ (S.Q i x)) (φ O) ≤ s) :
    Schedule S (m+1) (Orders.density (f (levels S.n))) := by
  obtain ⟨z,g,b⟩ := radius t (p.shift O) small
    (fun i a x d => by
      rw [Bundle.translated_foot,p.invariant.zero]
      exact size _ a _ d)
  have e (i) : Guard.band (S.inUnits O one_pos) i = Guard.band S i :=
    congrArg Dyadic.idx (div_one (S.r i))
  refine ⟨z,?_,b⟩
  intro i l j a h
  exact (e i).symm.trans ((g i l j a h).trans (e j))

structure Small (S : Sample R3 χ) (c ε η J : ℝ) (w : Finset S.label → ℝ)
    (tag : Keys S n) (val : Value S) (φ : Scale) : Prop extends Course S c ε η J w tag val φ where
  short : ∀ i ∈ S.M, S.d i ≤ η*w i

theorem Small.sub (p : Small S c ε η J w tag val φ) (a : I ⊆ S.M) :
    Small (S.within I a) c ε η J w tag val φ := ⟨p.toCourse.sub a,fun _ h => p.short _ (a h)⟩

/-- A spatial group with short actual chords splits into a bounded
number of balls of the smaller radius required by the inner order. -/
theorem smaller_balls (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (h : Setup c ε η J) :
    ∃ a : ℕ, ∀ {Q : Sample R3 χ → Prop} S w (φ : R3 → E) Z, Gauge S φ S.d →
      (∀ i ∈ S.M, S.d i ≤ η*w i) → OneBand S.M w →
      (∀ i ∈ S.M, ∀ x ∈ i, dist (φ (S.Q i x)) (φ Z) ≤ 2*w i) →
      (∀ I (sub : I ⊆ S.M) O B, 0 < B → (∀ i ∈ I, w i ∈ Set.Icc B (2*B)) →
        (∀ i ∈ I, ∀ x ∈ i, dist (φ (S.Q i x)) (φ O) ≤ ε*B) → Q (S.within I sub)) →
      Cover Q a S := by
  obtain ⟨l,d,a⟩ := mesh E 4 (half_pos h.pe)
  refine ⟨Fintype.card (Fin l),?_⟩
  rintro Q S w φ Z p short ⟨B,pb,band⟩ close last
  obtain ⟨u,b⟩ := S.choose_role 0
  let v := fun i => B⁻¹ • (φ (S.Q i (u i))-φ Z)
  have fit (i) (mi : i ∈ S.M) : ‖v i‖ ≤ 4 := by
    unfold v
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ pb,← dist_eq_norm]
    linarith only [close i mi _ (b i mi).1,(band i mi).2]
  refine bounded_colors (d ∘ v) ?_
  rintro I sub ⟨j,l⟩ col
  refine last I sub (S.Q j (u j)) B pb (fun _ m => band _ (sub m)) ?_
  intro i m x e
  have z := a _ _ (fit i (sub m)) (fit j (sub l)) (col _ m _ l)
  unfold v at z
  rw [← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_lt_iff₀ pb,← dist_eq_norm] at z
  change dist (φ (S.Q i x)) (φ (S.Q j (u j))) ≤ _
  refine (dist_triangle _ (φ (S.Q i (u i))) _).trans ?_
  have spread := p.spread _ (sub m) _ e _ (b _ (sub m)).1
  linarith only [z,spread,short _ (sub m),
    mul_le_mul_of_nonneg_left (band _ (sub m)).2 h.ph.le,
    mul_le_mul_of_nonneg_right h.mesh pb.le,mul_pos h.pe pb]

theorem boxes (h : Setup c ε η J) (t : Trial (χ:=χ) c ε η J n m f) :
    ∃ a : ℕ, ∀ (S : Sample R3 χ) w (tag : Keys S n) val φ Z, Small S c ε η J w tag val φ →
      OneBand S.M w → (∀ i ∈ S.M, ∀ x ∈ i, dist (φ (S.Q i x)) (φ Z) ≤ 2*w i) →
      Cover (fun T => Schedule T (m+1) (Orders.density (f (levels S.n)))) a S := by
  obtain ⟨a,cut⟩ := smaller_balls (R3 × R3) h
  refine ⟨a,?_⟩
  intro S w tag val φ Z p b v
  refine cut S w φ Z p.metric p.short b v ?_
  intro I sub O B _ band near
  exact translated (O:=O) (s:=ε*B) t (p.toCourse.sub sub)
    (fun i m => mul_le_mul_of_nonneg_left (band i m).1 h.pe.le) near

end
end Voronoi.Breadth
