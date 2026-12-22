import Voronoi.Plateaus.Second

/-!
# Choosing axes for the first grouping and for comparisons between ranges
-/

namespace Voronoi.Plateaus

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
variable {tag : Keys S n} {axis : Fin n → R3}
variable {C₀ : Finset (Finset S.label × S.label)} {p₀ p₁ p₂ : Finset S.label × S.label}

variable {root : Finset S.label → Finset S.label}
open Paths

variable {h W₀ : Finset S.label → ℝ} {x' y' : S.label}
variable {F₀ : Finset (Finset S.label)}
variable {r : Finset S.label → ℕ}

def Axes (c ε J : ℝ) (n : ℕ) :=
  ∀ (S : Sample R3 χ) (a t w : Finset S.label → ℝ),
    (∀ i ∈ S.M, ∀ x ∈ i, ∃ U, ‖U‖ = 1 ∧ ∀ V, ‖U-V‖ ≤ c →
      Answer S c ε J (a i) (t i) (w i) i x V) →
    ∃ tag : Keys S n, ∃ axis : Fin n → R3, (∀ k, ‖axis k‖ = 1) ∧
      ∀ i ∈ S.M, ∀ x ∈ i, Answer S c ε J (a i) (t i) (w i) i x (axis (tag i x))

theorem axes (p : 0 < c) (ε J : ℝ) : ∃ n, Axes (χ:=χ) c ε J n := by
  obtain ⟨m,z,v,f⟩ := compass p
  let dir := fun k => if ‖v k‖ = 1 then v k else EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have unit (k) : ‖dir k‖ = 1 := by
    unfold dir
    split
    · assumption
    simp
  refine ⟨m,?_⟩
  intro S a t w b
  choose! U un ht using b
  let tag : Keys S m := fun i x => z (U i x)
  refine ⟨tag,dir,unit,?_⟩
  intro i mi x hx
  obtain ⟨d,l⟩ := f _ (un _ mi _ hx)
  refine ht i mi x hx (dir (tag i x)) ?_
  simpa only [tag,dir,if_pos d] using l

theorem Second.mixed (p : Second S c ε η J δ a t h I root n) (b : F₀ ⊆ I)
    (d : Axes (χ:=χ) c ε J m) (g : FixedWidth.Tagging (χ:=χ) c ε J n₀)
    (uniform : ∀ i ∈ F₀, ∀ j ∈ F₀, i = root i ↔ j = root j) :
    Mixed (S.within F₀ (b.trans p.inside)) c ε η J m n₀ (FixedWidth.report S δ root) := by
  have l := b.trans p.inside
  let T := S.within F₀ l
  have q := p.toData.sub l
  have z : 2*((0:ℕ)*δ) ≤ η := by simpa using p.setup.ph.le
  obtain ⟨tag,axis,unit,respond⟩ := d T a (fun i => t i/2) T.d
    (fun _ mi _ hx => q.answer mi (.start 0) z hx)
  refine ⟨a,fun i => t i/2,h,tag,axis,?_,q.pos,p.flat g b uniform⟩
  exact ⟨⟨p.setup,q.dir,q.cap,q.bands,fun _ mi => half_pos (q.pt _ mi),
    fun _ mi => q.strong mi,fun _ _ => le_rfl⟩,unit,q.pa,fun _ mi => p.below (b mi),
    fun _ mi _ mj => p.big (b mi) (b mj),
    fun _ mi _ mj e => q.jump mi mj (q.rise _ mi _ mj e).1,
    fun _ mi _ mj => p.sep _ (l mi) _ (l mj),
    fun _ mi _ mj e _ hx _ hy => q.across mi mj e hx hy,respond⟩

theorem Second.split (p : Second S c ε η J δ a t h I root n)
    (d : Axes (χ:=χ) c ε J m) (g : FixedWidth.Tagging (χ:=χ) c ε J n₀) :
    Either c ε η J m n₀ (S.within I p.inside) := by
  let z := fun i => decide (i = root i)
  refine ⟨z,?_⟩
  intro i _
  let U := ((S.within I p.inside).piece z i).M
  have sub : U ⊆ I := fun _ h => (mem_fiber.mp h).1
  have col (j) (m : j ∈ U) : z j = z i := (mem_fiber.mp m).2
  have q := p.mixed sub d g (by
    intro j hj k hk
    have e := (col _ hj).trans (col _ hk).symm
    exact ⟨fun h => of_decide_eq_true (e.symm.trans (decide_eq_true h)),
      fun h => of_decide_eq_true (e.trans (decide_eq_true h))⟩)
  by_cases e : z i = true
  · refine .inl ⟨_,q,?_⟩
    intro j hj
    have a : j = root j := of_decide_eq_true ((col _ hj).trans e)
    exact (congrArg S.d a).trans (if_pos a).symm
  refine .inr ⟨_,q,?_⟩
  intro j hj
  have ne : j ≠ root j := fun r => e ((col _ hj).symm.trans (decide_eq_true r))
  have a := sub hj
  have m := p.inside a
  have r := p.report (p.pos _ m)
  have v := r.path j (singleton (h:=h) a)
  have l := ((Paths.reached v.2).resolve_left ne).2
  rw [FixedWidth.report,if_neg ne]
  exact r.short (r.sub (singleton (h:=h) a)) v.1 l

end
end Voronoi.Plateaus
