import Voronoi.Local.Bounds

/-!
# At a terminal group the reported sizes are equal
-/

namespace Voronoi.Local

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {A₀ : Finset R3} {C₀ : Finset S.label → Finset R3} {r₀ : Finset S.label → ℕ}
variable {F₀ : Finset (Finset S.label)} {o : Finset S.label → Finset S.label}
open Stations

namespace Offers
variable (v : Offers P S c ε η J δ a t C₀ r₀ I root n F₀ o w p)
include v

theorem terminal (low : 100*c ≤ (P.atQ 0).δ)
    (fixed : ∀ i ∈ F₀, First S t C₀ r₀ root o w p i) {A : Finset (Finset S.label)}
    (sub : A ⊆ F₀) (band : OneBand A w) (ne : A.Nonempty) :
    ∃ D T U, (∀ i ∈ A, w i = D) ∧
      Travel.Range (P.atQ (levels S.n)) (S.within A ((sub.trans v.sub).trans v.inside)) T D U := by
  obtain ⟨i,mi⟩ := ne
  obtain ⟨E,_,e⟩ := band
  have eq (j) (mj : j ∈ A) := v.one_band (sub mj) (sub mi) (e j mj) (e i mi)
  have u := (sub.trans v.sub).trans v.inside
  let T := Falling.threshold P*w i
  have cost : 1000000*Width.cut (P.atQ 0)*w i ≤ T := le_rfl
  have g : Travel.Window (P.atQ 0) (S.within A u) T (w i) c a t := by
    refine ⟨v.toMeasurements.sub u,v.ps (sub mi),cost,
      fun j m => (v.fit (sub m)).1.trans_eq (eq j m),fun _ m => v.small _ (u m),?_⟩
    intro j mj
    have d := v.start (sub mj)
    rw [← (fixed _ (sub mj)).1] at d
    unfold T
    rw [← eq _ mj,(fixed _ (sub mj)).2.1,← mul_assoc,mul_comm (Falling.threshold P)]
    exact d
  obtain ⟨U,cap⟩ := v.faces
  refine ⟨_,_,U,eq,(g.thin (fun _ m => v.near _ (u m))).strides,
    ⟨cap.unit,fun _ m => cap.near _ (u m)⟩,g.pos,cost,g.short,?_,?_⟩
  · intro j m k z r
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [v.setup.high])
      (S.positive_r _ (u m)).le) (v.bands j (u m) k (u z) r)
  intro j m x hx k z y hy
  exact (v.cap j (u m) x hx k (u z) y hy).trans
    (show c ≤ (P.atQ 0).δ/8 by linarith only [v.setup.pos,low])

end Offers

namespace Saved
variable (v : Saved P S c ε η J δ a t C₀ r₀ I root n)
include v

theorem roots (low : 100*c ≤ (P.atQ 0).δ) (l : F₀ ⊆ I) (fix : ∀ i ∈ F₀, i = root i) :
    Local.Roots P c ε η J (S.within F₀ (l.trans v.inside)) := by
  obtain ⟨o,w,p,z,h⟩ := v.offer_roots l fix
  obtain ⟨B,hb,e,_⟩ := z.report
  refine ⟨B,_,hb,?_⟩
  rw [e]
  exact fun _ sub band ne => z.terminal low h sub band ne

theorem borrowers (l : F₀ ⊆ I) (ne : ∀ i ∈ F₀, i ≠ root i) :
    Local.Borrowers c ε η J (S.within F₀ (l.trans v.inside)) := by
  obtain ⟨o,w,p,z,h⟩ := v.offer_others l ne
  obtain ⟨B,hb,e,b⟩ := z.report
  refine ⟨B,_,hb,?_⟩
  rw [e,b]
  exact ⟨fun _ m => (z.below m (h _ m)).1,fun _ m => (z.below m (h _ m)).2⟩

end Saved

def Ready (P : Angles) (c ε η J : ℝ) (S : Sample R3) :=
  ∃ a t C₀ r₀, Region P S c ε η J (unitCost η (levels S.n)) a t C₀ r₀

theorem ready (V : Motion) (P : Angles) (p₀ : Setup c ε η J)
    (low : 100*c ≤ (P.atQ 0).δ) : Guard.Bound (χ:=none) (Ready P c ε η J) := by
  obtain ⟨n,f,h,d⟩ := Synchrony.local_test P p₀.pos low
  have v : AngleTest (χ:=none) c (n+1) f := d
  let R := fun S : Sample R3 => ∃ z : Finset S.label → Bool, ∀ i ∈ S.M,
    Local.Roots P c ε η J (S.piece z i) ∨ Local.Borrowers c ε η J (S.piece z i)
  have both : Guard.Bound (χ:=none) R :=
    (Local.roots V P p₀ v h).split (Local.borrowers V p₀ v h) (fun _ u => u)
  refine Plateaus.half both ?_
  rintro S ⟨a,t,C₀,r₀,b⟩
  obtain ⟨I,r,m,q⟩ := save b
  let z := fun i => decide (i = r i)
  refine ⟨I,q.inside,m,z,?_⟩
  intro i _
  let U := ((S.within I q.inside).piece z i).M
  have sub : U ⊆ I := fun _ h => (mem_fiber.mp h).1
  have col (j) (u : j ∈ U) : z j = z i := (mem_fiber.mp u).2
  by_cases e : z i = true
  · exact .inl (q.roots low sub (fun _ m => of_decide_eq_true ((col _ m).trans e)))
  exact .inr (q.borrowers sub (fun _ m f => e ((col _ m).symm.trans (decide_eq_true f))))

end
end Voronoi.Local
