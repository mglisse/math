import Voronoi.Exponent.Geometry

/-!
# Exact and weak sets of nearest lines and their marks

The labels are arbitrary. A skew family here is disjoint with
no parallel pair. Radius and contact diameter are positive at
a mark, and the latter is attained by two supporting labels.
-/

namespace Voronoi.Exponent.Nearest

open Finset
open scoped Classical

variable {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L : α → Site E} {S : Finset α} {x y : α} {X : E} {r d : ℝ}

structure Skew (L : α → Site E) : Prop where
  disjoint : ∀ x y, x ≠ y → ∀ t s, (L x).atStation t ≠ (L y).atStation s
  angle : ∀ x y, x ≠ y → -1 < inner ℝ (L x).u (L y).u ∧ inner ℝ (L x).u (L y).u < 1

theorem Skew.feet (sk : Skew L) (ne : x ≠ y) (X : E) :
    (L x).foot X ≠ (L y).foot X := sk.disjoint _ _ ne _ _

/-- Every specified site wins. Other sites are allowed to tie. -/
def Weak (L : α → Site E) (S : Finset α) (x : E) :=
  ∀ i ∈ S, ∀ j, (L j).score x ≤ (L i).score x

def Exact (L : α → Site E) (S : Finset α) (X : E) : Prop :=
  ∀ x, x ∈ S ↔ ∀ y, (L y).score X ≤ (L x).score X

theorem exact_iff : Exact L S X ↔
    ∀ x, x ∈ S ↔ ∀ (y : α) (s : ℝ), ‖(L x).residual X‖ ≤ ‖X-(L y).atStation s‖ := by
  apply forall_congr'
  intro i
  apply iff_congr Iff.rfl
  constructor
  · intro best j t
    have le : ‖(L i).residual X‖^2 ≤ ‖X-(L j).atStation t‖^2 := by
      rw [Site.distance,Site.distance_decomposition]
      linarith only [best j,sq_nonneg (t-(L j).station X)]
    exact le_of_sq_le_sq le (norm_nonneg _)
  · intro near j
    have a := pow_le_pow_left₀ (norm_nonneg _) (near j ((L j).station X)) 2
    rw [Site.distance,Site.distance_decomposition,sub_self] at a
    linarith only [a]

theorem Exact.win (w : Exact L S X) (hx : x ∈ S) (y : α) :
    (L y).score X ≤ (L x).score X := (w x).mp hx y

theorem Exact.tie (w : Exact L S X) (hx : x ∈ S) (hy : y ∈ S) :
    (L x).score X = (L y).score X := le_antisymm (w.win hy x) (w.win hx y)

theorem Exact.strict (w : Exact L S X) (hx : x ∈ S) (hy : y ∉ S) :
    (L y).score X < (L x).score X :=
  lt_of_not_ge fun le => hy ((w y).mpr fun z => (w.win hx z).trans le)

theorem Exact.radius (w : Exact L S X) (hx : x ∈ S) (hy : y ∈ S) :
    ‖(L x).residual X‖ = ‖(L y).residual X‖ := by
  have eq : ‖(L x).residual X‖^2 = ‖(L y).residual X‖^2 := by
    rw [Site.distance,Site.distance,w.tie hx hy]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp eq

/-- With the default parameter the mark includes *all* winners. A
nonempty parameter will be used for a list of specified winners with
bounded exceptions in the tests on two colors. -/
abbrev Leads (χ : Option ℕ) (L : α → Site E) (S : Finset α) (X : E) : Prop :=
  match χ with
  | none => Exact L S X
  | some _ => Weak L S X

variable {χ : Option ℕ}

theorem Leads.win (w : Leads χ L S X) (hx : x ∈ S) (y : α) :
    (L y).score X ≤ (L x).score X := by
  cases χ
  · exact Exact.win w hx y
  · exact w _ hx y

theorem Leads.tie (w : Leads χ L S X) (hx : x ∈ S) (hy : y ∈ S) :
    (L x).score X = (L y).score X := le_antisymm (w.win hy x) (w.win hx y)

theorem Leads.nearest (w : Leads χ L S X) (hx : x ∈ S) (y : α) (s : ℝ) :
    ‖(L x).residual X‖ ≤ ‖X-(L y).atStation s‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Site.distance,Site.distance_decomposition]
  linarith only [w.win hx y,sq_nonneg (s-(L y).station X)]

theorem Leads.radius (w : Leads χ L S X) (hx : x ∈ S) (hy : y ∈ S) :
    ‖(L x).residual X‖ = ‖(L y).residual X‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Site.distance,Site.distance,w.tie hx hy]

structure Mark (L : α → Site E) (S : Finset α) (X : E) (r d : ℝ)
    (χ : Option ℕ := none) : Prop where
  wins : Leads χ L S X
  pos : 0 < d
  cap : d ≤ 2*r
  radius : ∀ x ∈ S, ‖(L x).residual X‖ = r
  spread : ∀ x ∈ S, ∀ y ∈ S, dist ((L x).foot X) ((L y).foot X) ≤ d
  attained : ∃ x ∈ S, ∃ y ∈ S, dist ((L x).foot X) ((L y).foot X) = d

theorem Mark.positive (m : Mark L S X r d χ) : 0 < r := by linarith only [m.pos,m.cap]

theorem Mark.far (m : Mark L S X r d χ) (O : E) :
    ∃ x ∈ S, d/2 ≤ dist ((L x).foot X) O := by
  obtain ⟨i,hi,j,hj,eq⟩ := m.attained
  rcases le_or_gt (d/2) (dist ((L i).foot X) O) with a|a
  · exact ⟨i,hi,a⟩
  exact ⟨j,hj,by linarith only [a,eq,dist_triangle_right ((L i).foot X) ((L j).foot X) O]⟩

theorem Leads.mark (w : Leads χ L S X)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (L i).foot X ≠ (L j).foot X)
    (two : 1 < S.card) : ∃ r d, Mark L S X r d χ := by
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp two
  let f (e : α × α) := dist ((L e.1).foot X) ((L e.2).foot X)
  have both : (a,b) ∈ S ×ˢ S := mem_product.mpr ⟨ha,hb⟩
  obtain ⟨⟨i,j⟩,ij,max⟩ := exists_max_image (S ×ˢ S) f ⟨_,both⟩
  obtain ⟨hi,hj⟩ := mem_product.mp ij
  have p := (dist_pos.mpr (sep _ ha _ hb ab)).trans_le (max _ both)
  let r := ‖(L a).residual X‖
  have rad (x : α) (hx : x ∈ S) : dist X ((L x).foot X) = r := by
    rw [dist_eq_norm]
    exact w.radius hx ha
  refine ⟨r,f (i,j),w,p,?_,fun _ hx => w.radius hx ha,
    fun x hx y hy => max (x,y) (mem_product.mpr ⟨hx,hy⟩),i,hi,j,hj,rfl⟩
  exact (dist_triangle_left ((L i).foot X) ((L j).foot X) X).trans_eq
    (by rw [rad i hi,rad j hj,two_mul])

theorem Exact.mark (w : Exact L S X) (sk : Skew L) (two : 1 < S.card) :
    ∃ r d, Mark L S X r d :=
  Leads.mark (χ:=none) w (fun _ _ _ _ ne => sk.feet ne X) two

theorem Mark.neighbor (m : Mark L S X r d χ) (x : α) :
    ∃ y ∈ S, d/2 ≤ dist ((L y).foot X) ((L x).foot X) ∧ y ≠ x := by
  obtain ⟨y,hy,b⟩ := m.far ((L x).foot X)
  refine ⟨y,hy,b,?_⟩
  intro eq
  rw [eq,dist_self] at b
  linarith only [m.pos,b]

end Voronoi.Exponent.Nearest
