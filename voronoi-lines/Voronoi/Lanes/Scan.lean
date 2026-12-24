import Voronoi.Lanes.Pick

/-!
# Recovering an observation in a traversal or a direction through its whole path
-/

namespace Voronoi.Lanes

open Finset Timeline Tickets Branches
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {x y : ι → τ} {w w' : γ → τ}
variable {b n D K L h m F : ℕ}

variable [LinearOrder τ] {A B : Finset ((α × α) × γ)} {out out' : τ → α → Finset α}

def Scan (I : Finset ι) (p q : ι → γ) (e : ι → α × α) (w : γ → τ)
    (A : Finset ((α × α) × γ)) (out : τ → α → Finset α) :=
  ∀ i ∈ I, ∃ a, (e i,a) ∈ A ∧ w a ≤ w (q i) ∧
    (w a < w (p i) → Send out (w a) (w a) (w (q i)) (e i))

/-- The selected endpoints are actual cells. At an unlisted demand
the interval covers the whole traversal segment, including its ends. -/
theorem scan (cut : Ends J (w ∘ q) e k n D)
    (hit : ∀ i ∈ I, ∃ j ∈ J, e j = e i ∧ w (p i) ≤ w (q j) ∧ w (q j) ≤ w (q i)) :
    ∃ A, A.card ≤ n+n ∧ Scan I p q e w A cut.out := by
  let f := fun i => (e i,q i)
  let L := (J.image cut.start).image f
  let H := (J.image cut.stop).image f
  refine ⟨L ∪ H,(card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans cut.size)
    (card_image_le.trans cut.stop_size)),?_⟩
  intro i m
  obtain ⟨j,u,d,l,r⟩ := hit i m
  have a : (e i,q (cut.start j)) ∈ L := mem_image.mpr
    ⟨_,mem_image_of_mem cut.start u,Prod.ext ((cut.begin_edge u).trans d) rfl⟩
  have b : (e i,q (cut.stop j)) ∈ H := mem_image.mpr
    ⟨_,mem_image_of_mem cut.stop u,Prod.ext ((cut.stop_edge u).trans d) rfl⟩
  have first : w (q (cut.start j)) ≤ w (q j) := (cut.first u).2
  have last : w (q j) ≤ w (q (cut.stop j)) := (cut.last u).2
  rcases le_or_gt (w (q (cut.stop j))) (w (q i)) with t|t
  · exact ⟨_,mem_union_right _ b,t,fun z => (z.not_ge (l.trans last)).elim⟩
  refine ⟨_,mem_union_left _ a,first.trans r,fun _ => ⟨le_rfl,cut.dir j,?_⟩⟩
  intro v x y
  rw [←d]
  exact cut.live u ((first.trans r).trans_lt t) v x (y.trans t.le)

variable [Fintype α]

theorem prepare (size : I.card ≤ 2^h) (big : 2 ≤ b) (low : ∀ i ∈ I, w (p i) ≤ w (q i))
    (list₀ : units I e k ≤ K) (runs : RunsOf I (w ∘ q) e k)
    (test : Test I (w ∘ p) (w ∘ q) e k b D) :
    ∃ A out, A.card ≤ toll b h*K + toll b h*K ∧
      (∀ t x, (out t x).card ≤ load b h D) ∧ Scan I p q e w A out := by
  obtain ⟨J,s,g,u⟩ := pick (x:=w ∘ p) (y:=w ∘ q) e low
  obtain ⟨a⟩ := ends ((card_le_card s).trans size) big (runs.sub s) (test.picked s g)
  obtain ⟨c⟩ := a.larger (Nat.mul_le_mul_left (toll b h) ((units_sub s e k).trans list₀)) le_rfl
  obtain ⟨A,z,f⟩ := scan c (I:=I) (p:=p) u
  exact ⟨A,c.out,z,c.degree,f⟩

end
end Voronoi.Lanes
