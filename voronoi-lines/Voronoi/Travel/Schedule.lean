import Voronoi.Travel.Annuli
import Voronoi.Ribbon.Spatial

/-!
# The normal order inside one spatial group
-/

namespace Voronoi.Travel

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}
variable {signs : Bool → Bool} {V₀ W₀ : R3} {B₀ : ℕ}
variable {p : Polar.Test R3 q χ} {g : Finset S.label → Finset S.label}
variable {z₀ : Finset S.label → R3} {b₁ : ℕ}
variable {r₁ : ℝ} {a₁ : Annuli b₁ K}

theorem Range.sub (v : Range p S T D U) (s : I ⊆ S.M) :
    Range p (S.within I s) T D U :=
  ⟨v.strides.sub s,⟨v.cap.unit,fun _ a => v.cap.near _ (s a)⟩,v.pos,v.cost,
    fun _ a => v.short _ (s a),
    fun _ a _ b => v.bands _ (s a) _ (s b),
    fun _ a _ x _ b => v.common _ (s a) _ x _ (s b)⟩

theorem Marks.sub (v : Marks S z₀) (s : I ⊆ S.M) : Marks (S.within I s) z₀ :=
  ⟨fun _ a => v.head _ (s a)⟩

theorem schedule_at {j₀ : ℕ} (V : Motion χ) (P : Angles χ)
    (pv : Agreement.Bound j₀ (V.price V.need)) (pz : Agreement.Bound j₀ P.labels) :
    ∃ (m b : ℕ) (g : ℕ → ℕ), Agreement.Bound j₀ g ∧ ∀ (S : Sample R3 χ) T D U, Patch (P.atQ (levels S.n)) S T D U →
      Ribbon.Cover (fun Y => Ribbon.Schedule Y b (g (levels S.n))) m S := by
  obtain ⟨n,f,sl,d⟩ := trial_at V pv
  let p := P.atQ 0
  let K := max 40000 (max (32*p.K) (10000000000000000000*Width.cut p))
  have small : 40000 ≤ K := le_max_left _ _
  have large : 32*p.K ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have wide : 10000000000000000000*Width.cut p ≤ K :=
    (le_max_right _ _).trans (le_max_right _ _)
  let b₁ := 2*(p.b+(n+1))+1
  have fee := OneBand.density ((Agreement.Bound.const (2^b₁)).mul (pz.add sl))
  obtain ⟨N,pack⟩ := Spatial.packing R3 (8*K+2)
  obtain ⟨B,grid⟩ := Spatial.packing R3 4000
  refine ⟨B*2+1,Orders.Space.need N b₁,_,fee,?_⟩
  intro S T D U h
  obtain ⟨z,e⟩ := heads S
  obtain ⟨g,c,l,a⟩ := (space e h.pos).group grid
  refine ⟨c,l,?_⟩
  intro I sub ne col
  obtain ⟨i,m⟩ := ne
  let Y := S.piece c i
  have s : Y.M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have b : I ⊆ Y.M := fun _ u => mem_fiber.mpr ⟨sub u,col _ u _ m⟩
  have v : Scene (P.atQ (levels Y.n)) Y T D U z g := ⟨⟨h.toRange.sub s,fun _ m => h.box _ (s m)⟩,e.sub s,a.restrict i⟩
  letI : DecidableEq R3 := Classical.typeDecidableEq _
  obtain ⟨r,inj,lim⟩ := Orders.spatial Y.rank_size (by linarith only [small] : 0 < K) pack
    (b:=b₁) (w:=key Y D z g) (M:=Y.M)
    (fun _ j A => v.tally j A large wide small (P.bound _ Y) d (Nat.lt_succ_self _))
  refine ⟨r ∘ key Y D z g,?_,lim.sub (subset_univ _)
    (fun e _ => image_mono _ (occurrences_sub b e))⟩
  intro i hi j hj eq
  exact v.band (b hi) (b hj)
    (inj (mem_image_of_mem _ (b hi)) (mem_image_of_mem _ (b hj)) eq)

theorem schedule (V : Motion χ) (P : Angles χ) :
    ∃ (m b : ℕ) (g : ℕ → ℕ), Slow g ∧ ∀ (S : Sample R3 χ) T D U, Patch (P.atQ (levels S.n)) S T D U →
      Ribbon.Cover (fun Y => Ribbon.Schedule Y b (g (levels S.n))) m S := by
  obtain ⟨m,b,g,h,d⟩ := schedule_at V P (V.slow _).iterated P.slow.iterated
  exact ⟨m,b,g,h.slow,d⟩

end
end Voronoi.Travel

