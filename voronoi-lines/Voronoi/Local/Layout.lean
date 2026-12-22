import Voronoi.Local.Compare

/-!
# The station estimates on restrictions with a common cell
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

/-- Each selected contact lies in every reported cell. -/
def Centered (S : Sample R3) (I : Finset (Finset S.label))
    (C₀ : Finset S.label → Finset R3) :=
  ∀ i ∈ I, ∃ x ∈ i, ∀ j ∈ I, S.Q i x ∈ C₀ j

structure Layout (S : Sample R3) (c ε η J : ℝ) (B : Stations.Data S.label)
    (C₀ : Finset S.label → Finset R3) : Prop where
  setup : Setup c ε η J
  size : ∀ i ∈ S.M, S.d i ≤ B.size i
  mem : ∀ i ∈ S.M, ∀ x ∈ i, S.Q i x ∈ C₀ i
  grid : ∃ Z : Finset R3, ∃ f : Anchors.Grid Z, ∀ i ∈ S.M, ∃ l : ℕ, ∃ z,
    8*B.size i ≤ f.scale l ∧ C₀ i = Z.filter fun x => f.point l x = z
  plan : ∀ I (h : I ⊆ S.M), Centered S I C₀ ∨ OneBand I B.size →
    Stations.Plan (S.within I h) c ε η J B

namespace Offers
variable (v : Offers P S c ε η J δ a t C₀ r₀ I root n F₀ o w p)
include v

theorem length (mi : i ∈ F₀) :
    (i = root i ∧ p i = t (root i)) ∨ (i ≠ root i ∧ p i = S.d (root i)) := by
  rcases v.kind with h|h
  · exact .inl ⟨(h i mi).1,(h i mi).2.2.1⟩
  exact .inr ⟨(h i mi).1,(h i mi).2.2.1⟩

theorem report :
    ∃ B, Layout (S.within F₀ (v.sub.trans v.inside)) c ε η J B (C₀ ∘ o) ∧
      B.size = w ∧ B.diam = S.d ∘ root := by
  obtain ⟨b,hb⟩ := Stations.caps v.dir v.cap (by linarith only [v.choice,v.setup.pos])
  have prep (i) (mi : i ∈ F₀) (x) (hx : x ∈ i) :
      ∃ e : Bool, ∀ j ∈ F₀, x ∈ j → 10*‖S.Q j x-S.Q i x‖ ≤ S.d (root i) →
        Stations.Large (S.r i) (S.r j) (t (root i)) ‖normal S i x-normal S j x‖ →
        Stations.Turn S i j x (Angular.axes b e) (p i) := by
    obtain ⟨z,k⟩ := v.follows (v.sub mi) hx
    obtain ⟨W,d⟩ := Stations.probe v.toGroup v.setup.tiny k.root z k.mem hx
    refine ⟨Stations.sense b ((S.L x).residual W),?_⟩
    intro j mj xj u g
    refine k.compare d hb v.toGroup (v.source mj) xj u g ?_
    exact (v.length mi).symm.imp (fun e => e.2.le) (fun e => ⟨e.1,e.2.le⟩)
  choose! code h using prep
  let B : Stations.Data S.label := ⟨w,S.d ∘ root,p,t ∘ root,code,b⟩
  refine ⟨B,⟨v.setup,fun _ mi => (v.fit mi).1,fun _ mi _ hx => v.own mi hx,?_,?_⟩,rfl,rfl⟩
  · obtain ⟨Z,f,m⟩ := v.cells.grid
    refine ⟨Z,f,?_⟩
    intro i mi
    obtain ⟨l,z,r,e⟩ := m _ (v.place mi)
    refine ⟨l,z,?_,e⟩
    change 8*w i ≤ f.scale l
    linarith only [r,(v.sizes mi).2]
  intro U sub ok
  have a₀ : U ⊆ F₀ := sub
  have l := a₀.trans v.sub
  have l₀ := l.trans v.inside
  have u := v.toGroup.sub l₀
  have order (i) (mi : i ∈ U) (j) (mj : j ∈ U) (e : 2*w i ≤ w j) :
      stepsize S t J δ (root i) (root j) ∧ C₀ i ⊆ C₀ (root j) ∧ r₀ (root j) < r₀ (root i) := by
    rcases ok with f|⟨D,_,f⟩
    · obtain ⟨x,hx,x₁⟩ := f _ mi
      obtain ⟨y,hy,y₁⟩ := f _ mj
      exact v.ordering (a₀ mi) (a₀ mj) hx hy (x₁ _ mj) (y₁ _ mi) e
    have same := v.one_band (a₀ mi) (a₀ mj) (f _ mi) (f _ mj)
    linarith only [e,same,v.ps (a₀ mi)]
  refine ⟨⟨v.setup,v.large,u.dir,u.cap,⟨fun _ m => hb.direction _ (l₀ m),
      fun _ m => hb.near _ (l₀ m)⟩,u.bands,fun _ mi => (v.fit (a₀ mi)).1,
      fun _ mi => v.below_diam (l mi),fun _ mi => (v.fit (a₀ mi)).2,
      fun _ mi => (v.amount (a₀ mi)).1,fun _ mi => (v.amount (a₀ mi)).2,?_,?_⟩,?_,?_⟩
  · intro i mi
    change 1000000000*S.d i ≤ p i
    rcases v.length (a₀ mi) with e|e
    · rw [e.2,← e.1]
      exact v.toOrdinary.thin (l₀ mi)
    rw [e.2]
    exact v.thin_mark (l mi) e.1
  · intro i mi x hx j mj xj g w₀
    have h₀ := h i (a₀ mi) x hx j (a₀ mj) xj g w₀
    exact ⟨h₀.angle,h₀.amount⟩
  · intro i mi j mj e
    exact v.far (v.mem (l mi)) (v.mem (l mj)) (order _ mi _ mj e).1
  · intro i mi j mj e eq x hx hy
    obtain ⟨g,f,d⟩ := order _ mi _ mj e
    exact v.apart (l mi) (l mj) g f d eq hx hy

end Offers

end
end Voronoi.Local
