import Voronoi.Exponent.ParabolicData
import Voronoi.Exponent.SpanCuts

/-!
# The mixed test from separated blocks

The inputs are the scale and direction bounds, a strict witness at
some point of each span for each edge, and the two one-variable cut
bounds. The tolerance can be chosen by `precision` from c, K and n.
-/

namespace Voronoi.Exponent.Mixed

open Height Local Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type*} [Fintype α] [Fintype β]
variable {A : α → Site E} {B : β → Site E}
variable {u : Units E} {N v e₁ e₂ : E} {c K J H P ξ μ σ : ℝ}
variable {n D : ℕ} {a : ℕ → ℝ} {V : Finset ι} {l : ι → α} {m : ι → β}

theorem Precision.interval_leaf (d : Precision c K J μ σ ξ n a) (seed : Frame E)
    (ph : 0 < H) (scale : u.A = u.B^2/H) (cap : H/u.B ≤ ξ) (shift : |u.base|/u.B ≤ ξ)
    (flat : z u.s.N v = 0) (unit : ‖v‖ = 1)
    (left : Family u.s.N A e₁ u.base H K ξ (Icc u.B (2*u.B)))
    (right : Family u.s.N B e₂ u.base H K ξ (Icc u.B (2*u.B)))
    (gap : ∀ z ∈ V, c ≤ offset u.s.N H u.base (A (l z))-offset u.s.N H u.base (B (m z)))
    (usedLeft : ∀ i, ∃ z ∈ V, l z = i) (usedRight : ∀ i, ∃ z ∈ V, m z = i)
    (hits : ∀ t ∈ Icc u.B (2*u.B), ∀ z ∈ V, Hit A B (l z) (m z) u.s.N v t H c K ξ)
    (cuts : CutBound u.s (u.site ∘ A) (u.site ∘ B) V l m D)
    (many : D + (Fintype.card α ^ 2 + Fintype.card β ^ 2) < n)
    (ne : V.Nonempty) (simple : ∀ x ∈ V, ∀ y ∈ V, l x = l y → m x = m y → x = y) :
    ∃ z ∈ V, (∀ x ∈ V, l x = l z → x = z) ∨ (∀ x ∈ V, m x = m z → x = z) := by
  obtain ⟨z,hz⟩ := ne
  have hb : u.B ∈ Icc u.B (2*u.B) := ⟨le_rfl,by linarith only [u.pb]⟩
  obtain ⟨lSeen,rSeen⟩ := present d unit usedLeft usedRight (hits u.B hb)
  have pc := d.margins.positive
  have lf := left.role pc lSeen (l z)
  have rt := right.role pc rSeen (m z)
  let p := offset u.s.N H u.base (A (l z))
  let q := offset u.s.N H u.base (B (m z))
  let G := ((inner ℝ e₂ v)^2-(inner ℝ e₁ v)^2)/(2*(p-q))
  have g : c ≤ p-q := gap z hz
  have den : 0 < 2*(p-q) := mul_pos (by norm_num) (pc.trans_le g)
  have eq : 2*(p-q)*G = (inner ℝ e₂ v)^2-(inner ℝ e₁ v)^2 := mul_div_cancel₀ _ den.ne'
  have all := fun t ht y hy => (hits t ht y hy).near d unit g eq lf rt
    (left.param _ ht _) (right.param _ ht _)
  obtain ⟨_,lo,hi,sep⟩ := all _ hb _ hz
  exact parabolic_leaf seed d.margins d.budget ⟨ph,scale,cap,shift,flat,unit,lo,hi⟩
    lf rt eq sep d.small d.tiny d.base d.curve usedLeft usedRight
    (fun t ht y hy => (all t ht y hy).1) cuts many ⟨z,hz⟩ simple

theorem units {b : ℝ} (un : ‖N‖ = 1) (ph : 0 < H) (pb : 0 < b) (small : H/b ≤ 1) (P : ℝ) :
    ∃ u : Units E, u.s.N = N ∧ u.A = b^2/H ∧ u.B = b ∧ u.base = P := by
  let s : Scale E := ⟨N,un,H/b,div_pos ph pb,small⟩
  have eq : s.D = b/(b^2/H) := by change H/b = _; field_simp
  exact ⟨⟨s,b^2/H,b,by positivity,pb,eq,P⟩,rfl,rfl,rfl,rfl⟩

theorem Precision.blocks_leaf {ι' : Type*} {S : Finset ι'} {L R b : ι' → ℝ}
    {C : ℕ} {T : Set ℝ} (d : Precision c K J μ σ ξ n a) (seed : Frame E)
    (un : ‖N‖ = 1) (ph : 0 < H) (cap : ∀ t ∈ T, H/t ≤ ξ) (shift : ∀ t ∈ T, |P|/t ≤ ξ)
    (flat : z N v = 0) (unit : ‖v‖ = 1)
    (left : Family N A e₁ P H K ξ T) (right : Family N B e₂ P H K ξ T)
    (gap : ∀ z ∈ V, c ≤ offset N H P (A (l z))-offset N H P (B (m z)))
    (usedLeft : ∀ i, ∃ z ∈ V, l z = i) (usedRight : ∀ i, ∃ z ∈ V, m z = i)
    (spans : Spans S L R C) (pb : ∀ i ∈ S, 0 < b i)
    (inside : ∀ i ∈ S, Icc (b i) (2*b i) ⊆ Icc (L i) (R i))
    (sub : ∀ i ∈ S, Icc (L i) (R i) ⊆ T)
    (hits : ∀ i ∈ S, ∀ z ∈ V, ∃ t ∈ Icc (L i) (R i), Hit A B (l z) (m z) N v t H c K ξ)
    (first : FewCuts V (fun z t => Hit A B (l z) (m z) N v t H c K ξ) C)
    (cuts : ∀ w : Units E, CutBound w.s (w.site ∘ A) (w.site ∘ B) V l m D)
    (many : D + (Fintype.card α ^ 2 + Fintype.card β ^ 2) < n)
    (ne : V.Nonempty) (simple : ∀ x ∈ V, ∀ y ∈ V, l x = l y → m x = m y → x = y) :
    ∃ z ∈ V, (∀ x ∈ V, l x = l z → x = z) ∨ (∀ x ∈ V, m x = m z → x = z) := by
  obtain ⟨i,hi,all⟩ := spans.interval (A:=b) (B:=fun i => 2*b i) inside first hits
  have bt : Icc (b i) (2*b i) ⊆ T := (inside i hi).trans (sub i hi)
  have ht := bt (show b i ∈ Icc (b i) (2*b i) from ⟨le_rfl,by linarith only [pb i hi]⟩)
  obtain ⟨w,rfl,sc,bw,rfl⟩ := units un ph (pb i hi) ((cap _ ht).trans d.small) P
  rw [← bw] at sc all ht bt
  exact d.interval_leaf seed ph sc (cap _ ht) (shift _ ht) flat unit (left.subset bt)
    (right.subset bt) gap usedLeft usedRight all (cuts w) many ne simple

end Voronoi.Exponent.Mixed
