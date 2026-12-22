import Voronoi.Windows.Borrow
import Voronoi.Windows.Outer

/-!
# All starting marks of one pressure range report its greatest diameter
-/

namespace Voronoi.Windows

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

variable {y₀ y₁ : Finset S.label → Finset S.label}
open Plateaus (Step Cross Axes)
structure Sized (P : Angles χ) (S : Sample R3 χ) (t h : Finset S.label → ℝ) : Prop where
  low : ∀ i ∈ S.M, h i ≤ t i
  high : ∀ i ∈ S.M, 1000000*Width.cut (P.atQ 0)*S.d i ≤ h i
  cap : ∃ U, Travel.Cap S U

variable {r₀ : Finset S.label → Finset S.label}

theorem Sized.range (size : Sized P S t h) (p : Group S c J a t)
    (b : Setup c ε η J) (low : 100*c ≤ (P.atQ 0).δ)
    (v : Choice S h r₀) (high : ∀ i ∈ S.M, S.d i ≤ S.d (r₀ i)) (mi : i ∈ S.M)
    (u : I ⊆ S.M) (eq : ∀ j ∈ I, h j = h i) :
    ∃ U, Travel.Range (P.atQ (levels S.n)) (S.within I u) (h i) (S.d (r₀ i)) U := by
  let w := S.d ∘ r₀
  have cost : 1000000*Width.cut (P.atQ 0)*w i ≤ h i :=
    (size.high _ (v.mem _ mi)).trans_eq (v.band _ mi)
  have g : Travel.Window (P.atQ 0) (S.within I u) (h i) (w i) c a t := by
    refine ⟨p.toMeasurements.sub u,S.positive_d _ (v.mem _ mi),cost,?_,
      fun _ m => p.small _ (u m),fun _ m => (eq _ m).symm.trans_le (size.low _ (u m))⟩
    intro j mj
    exact (high _ (u mj)).trans_eq (congrArg S.d (v.same _ (u mj) _ mi (eq _ mj)))
  obtain ⟨U,cap⟩ := size.cap
  refine ⟨U,(g.thin (fun _ m => p.near _ (u m))).strides,⟨cap.unit,fun _ m => cap.near _ (u m)⟩,
    g.pos,cost,g.short,?_,?_⟩
  · intro j m k e r
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [b.high])
      (S.positive_r _ (u m)).le) (p.bands j (u m) k (u e) r)
  intro j m x hx k e y hy
  exact (p.cap j (u m) x hx k (u e) y hy).trans
    (show c ≤ (P.atQ 0).δ/8 by linarith only [b.pos,low])

theorem Kept.roots (p : Kept S c ε η J δ a t h I root n) (b : F₀ ⊆ I)
    (fixed : ∀ i ∈ F₀, i = root i) (d : Axes (χ:=χ) c ε J m)
    (low : 100*c ≤ (P.atQ 0).δ) (size : Sized P S t h) :
    AtRoots P c ε η J m (S.within F₀ (b.trans p.inside)) := by
  obtain ⟨r,v,high⟩ := extreme S h S.d
  have l := b.trans p.inside
  let T := S.within F₀ l
  let w := S.d ∘ r
  have q := p.toData.sub l
  have z : 2*((0:ℕ)*δ) ≤ η := by simpa using p.setup.ph.le
  obtain ⟨tag,axis,unit,respond⟩ := d T a (fun i => t i/2) T.d
    (fun _ mi _ hx => q.answer mi (.start 0) z hx)
  refine ⟨a,fun i => t i/2,h,w,tag,axis,?_,q.pos,
    fun _ mi _ mj eq => congrArg S.d (v.same _ (l mi) _ (l mj) eq),?_⟩
  · refine ⟨⟨p.setup,q.dir,q.cap,q.bands,fun _ mi => half_pos (q.pt _ mi),
      fun _ mi => q.strong mi,fun _ _ => le_rfl⟩,unit,q.pa,fun _ mi => high _ (l mi),
      ?_,fun _ mi _ mj => q.jump mi mj,?_,fun _ mi _ mj e _ hx _ hy => q.across mi mj e hx hy,respond⟩
    · intro i mi j mj e
      have m := v.mem _ (l mi)
      have g := p.rise _ m _ (l mj) ((v.band _ (l mi)).trans_lt e)
      change 4*S.d (r i) ≤ S.d j
      linarith only [p.tiny m (l mj) g.1,S.positive_d _ m,
        mul_le_mul_of_nonneg_right (p.low.trans p.setup.hc) (S.positive_d _ (l mj)).le]
    intro i mi j mj band e x hx hy
    have y := p.apart (S:=S) (x:=x) (b mi) (b mj) band
    rw [← fixed _ mi,← fixed _ mj] at y
    exact y e e hx hy
  intro i mi A sub eq
  have u : A ⊆ S.M := sub.trans l
  exact ⟨_,size.range p.toGroup p.setup low v high (l mi) u eq⟩

def Ready (P : Angles χ) (c ε η J : ℝ) (S : Sample R3 χ) :=
  ∃ a t h, Data S c ε η J (unitCost η (levels S.n)) a t h ∧ Sized P S t h

theorem ready (V : Motion χ) (P : Angles χ) (p : Setup c ε η J)
    (g : 100*c ≤ (P.atQ 0).δ) : Guard.Bound (χ:=χ) (Ready P c ε η J) := by
  obtain ⟨m,d⟩ := Plateaus.axes (χ:=χ) p.pos ε J
  let R := fun S : Sample R3 χ => ∃ z : Finset S.label → Bool, ∀ i ∈ S.M,
    AtRoots P c ε η J m (S.piece z i) ∨ Planned 2 c ε η J m (S.piece z i)
  have both : Guard.Bound (χ:=χ) R := (atRoots V P p g m).split (planned V P p g 2 m) (fun _ h => h)
  refine Plateaus.half both ?_
  rintro S ⟨a,t,h,q,size⟩
  obtain ⟨I,r,b,v⟩ := keep q
  let z := fun i => decide (i = r i)
  refine ⟨I,v.inside,b,z,?_⟩
  intro i _
  let U := ((S.within I v.inside).piece z i).M
  have sub : U ⊆ I := fun _ h => (mem_fiber.mp h).1
  have col (j) (m : j ∈ U) : z j = z i := (mem_fiber.mp m).2
  by_cases e : z i = true
  · exact .inl (v.roots sub (fun _ m => of_decide_eq_true ((col _ m).trans e)) d g size)
  exact .inr (v.borrowers sub (fun _ m f => e ((col _ m).symm.trans (decide_eq_true f))) d)

end
end Voronoi.Windows
