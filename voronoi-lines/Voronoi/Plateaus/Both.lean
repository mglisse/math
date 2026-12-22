import Voronoi.Plateaus.Axes

/-!
# Counting the roots and borrowers from the first grouping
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

def Rooted (c ε η J : ℝ) (S : Sample R3 χ) :=
  ∃ a t h, Roots S c ε η J (unitCost η (levels S.n)) a t h

def Ready (c ε η J : ℝ) (S : Sample R3 χ) :=
  ∃ a t h, Data S c ε η J (unitCost η (levels S.n)) a t h

namespace Kept
variable (p : Kept S c ε η J δ a t h I root n)
include p

theorem roots (b : F₀ ⊆ I) (fixed : ∀ i ∈ F₀, i = root i) :
    Roots (S.within F₀ (b.trans p.inside)) c ε η J δ a t h := by
  refine ⟨p.toData.sub _,?_⟩
  intro i mi j mj band lt x xi xj
  have g := (p.rise _ (p.inside (b mi)) _ (p.inside (b mj)) lt).1
  have v := p.apart (S:=S) (x:=x) (b mi) (b mj) band
  rw [← fixed _ mi,← fixed _ mj] at v
  exact v g lt xi xj

theorem borrowers (b : F₀ ⊆ I) (other : ∀ i ∈ F₀, i ≠ root i)
    (d : Axes (χ:=χ) c ε J m) :
    Planned 2 c ε η J m (S.within F₀ (b.trans p.inside)) := by
  have l := b.trans p.inside
  let T := S.within F₀ l
  have q := p.toData.sub l
  have f (i) (mi : i ∈ F₀) := p.mem (b mi)
  have short (i) (mi : i ∈ F₀) := p.smaller (b mi) (other _ mi)
  have low (i) (mi : i ∈ F₀) (j) (mj : j ∈ F₀) (e : S.d (root i) ≤ S.d (root j)) :=
    (short _ mi).trans_le (p.mono (f _ mi) (f _ mj) e)
  obtain ⟨tag,axis,unit,respond⟩ := d T (a ∘ root) (fun i => t (root i)/2) (S.d ∘ root) (by
    intro i mi x hx
    obtain ⟨v,u,g⟩ := p.answer (f _ mi) (p.path _ (b mi)).2 p.cost hx
    exact ⟨v,u,fun _ e => (g _ e).sub l⟩)
  refine ⟨_,_,_,tag,axis,⟨p.setup,q.dir,q.cap,q.bands,
    fun _ mi => half_pos (p.pt _ (f _ mi)),fun _ mi => p.strong (f _ mi),?_⟩,
    le_rfl,by linarith only [p.setup.tiny],unit,fun _ mi => p.pa _ (f _ mi),
    fun _ mi => .inr (p.short (b mi) (other _ mi)),
    fun _ mi _ mj => p.jump (f _ mi) (f _ mj),?_,?_,fun _ mi _ hx => .inl (respond _ mi _ hx)⟩
  · intro i mi
    change S.d i ≤ S.d (root i)
    linarith only [S.positive_d _ (l mi),(p.rise _ (l mi) _ (f _ mi) (short _ mi)).1]
  · intro i mi j mj band gap x hx hy
    refine p.apart (b mi) (b mj) band gap (low _ mi _ mj ?_) hx hy
    change 2*S.d (root i) ≤ S.d (root j) at gap
    linarith only [gap,S.positive_d _ (f _ mi)]
  intro i mi j mj _ e x hx y hy
  exact p.across (l mi) (f _ mj) (low _ mi _ mj e) hx hy

end Kept

theorem half {Q R : Sample R3 χ → Prop} (d : Guard.Bound (χ:=χ) R)
    (keep : ∀ (S : Sample R3 χ), Q S → ∃ I, ∃ b : I ⊆ S.M, S.M.card ≤ 2*I.card ∧ R (S.within I b)) :
    Guard.Bound (χ:=χ) Q := by
  obtain ⟨f,s,w⟩ := d
  refine ⟨_,(Repetition.Small.const 2).mul s,?_⟩
  intro S h
  obtain ⟨I,b,l,u⟩ := keep S h
  have e : I.card ≤ (Count.support S.M).card * f (levels S.n) :=
    (w _ u).trans (Nat.mul_le_mul_right _ (card_le_card (support_mono b)))
  exact l.trans ((Nat.mul_le_mul_left 2 e).trans_eq (by ring))

theorem ready (V : Motion χ) (P : Angles χ) (p : Setup c ε η J)
    (g : 100*c ≤ (P.atQ 0).δ) : Guard.Bound (χ:=χ) (Ready c ε η J) := by
  obtain ⟨m,d⟩ := axes (χ:=χ) p.pos ε J
  obtain ⟨m',u⟩ := FixedWidth.tagging (χ:=χ) p
  have main : Guard.Bound (χ:=χ) (Rooted c ε η J) := by
    refine half (either V P p g m m') ?_
    rintro S ⟨a,t,h,q⟩
    obtain ⟨I,r,b,v⟩ := second q
    exact ⟨I,v.inside,b,v.split d u⟩
  let R := fun S : Sample R3 χ => ∃ z : Finset S.label → Bool, ∀ i ∈ S.M,
    Rooted c ε η J (S.piece z i) ∨ Planned 2 c ε η J m (S.piece z i)
  have both : Guard.Bound (χ:=χ) R := main.split (planned V P p g 2 m) (fun _ h => h)
  refine half both ?_
  rintro S ⟨a,t,h,q⟩
  obtain ⟨I,r,b,v⟩ := keep q
  let z := fun i => decide (i = r i)
  refine ⟨I,v.inside,b,z,?_⟩
  intro i _
  let U := ((S.within I v.inside).piece z i).M
  have sub : U ⊆ I := fun _ h => (mem_fiber.mp h).1
  have col (j) (m : j ∈ U) : z j = z i := (mem_fiber.mp m).2
  by_cases e : z i = true
  · exact .inl ⟨a,t,h,v.roots sub (fun _ m => of_decide_eq_true ((col _ m).trans e))⟩
  exact .inr (v.borrowers sub (fun _ m f => e ((col _ m).symm.trans (decide_eq_true f))) d)

end
end Voronoi.Plateaus
