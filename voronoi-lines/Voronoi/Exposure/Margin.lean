import Voronoi.Exposure.Tangent
import Voronoi.Exponent.Roles

/-!
# Keeping strict comparisons under a common change of all sites
-/

namespace Voronoi.Exposure

open Finset Exponent Exponent.Nearest Set Filter
open scoped Classical Topology
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

open Fan

structure Aim (L : α → Site R3) (i j : α) (x : R3) (V : Finset α) (v : R3) : Prop where
  tangent : inner ℝ (grad L i j x) v = 0
  gains : ∀ l ∈ V, l ≠ i → l ≠ j → (L l).score x = (L i).score x →
    0 < inner ℝ (grad L i l x) v

structure Pair (L : α → Site R3) (i j : α) (V : Finset α) (y : R3) : Prop where
  tie : (L i).score y = (L j).score y
  strict : ∀ l ∈ V, l ≠ i → l ≠ j → (L l).score y < (L i).score y

theorem aim (h : Visible L V x i j) : ∃ v, Aim L i j x V v := by
  obtain ⟨v,a,b⟩ := h
  refine ⟨v,?_,?_⟩
  · rw [real_inner_comm,grad,inner_sub_right,a,sub_self]
  · intro l m u q t
    rw [real_inner_comm,grad,inner_sub_right]
    exact sub_pos.mpr (b _ m u q t)

theorem Aim.sub (g : Aim L i j x V v) (sub : U ⊆ V) : Aim L i j x U v :=
  ⟨g.tangent,fun _ m => g.gains _ (sub m)⟩

theorem Aim.between (g : Aim L i j x V v) (h : Aim L i j x V w) (r : s ∈ Icc (0:ℝ) 1) :
    Aim L i j x V ((1-s) • v + s • w) := by
  refine ⟨by rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,g.tangent,
    h.tangent,mul_zero,mul_zero,add_zero],?_⟩
  intro l m a b eq
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  have u := g.gains l m a b eq
  have t := h.gains l m a b eq
  rcases r.1.eq_or_lt with e|e
  · simpa [← e] using u
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr r.2) u.le) (mul_pos e t)

variable {N : R3} {P : (α → Site R3) → R3 → Prop}

theorem Base.near (g : Base L i j x N)
    (openP : ∀ᶠ q : (α → Site R3) × R3 in 𝓝 (L,x), P q.1 q.2) :
    ∀ᶠ q : (α → Site R3) × R3 in 𝓝 (L,x),
      ContinuousAt (fun z : (α → Site R3) × R3 => correct z.1 i j N z.2) q ∧
      (q.1 i).score (correct q.1 i j N q.2) = (q.1 j).score (correct q.1 i j N q.2) ∧
      P q.1 (correct q.1 i j N q.2) := by
  have f := (continuousAt_fst (p:=(L,x))).tendsto.prodMk_nhds
    g.around.self_of_nhds.1.tendsto
  dsimp only at f
  rw [g.id] at f
  filter_upwards [g.around,f.eventually openP] with q a b
  exact ⟨a.1,sub_eq_zero.mp a.2,b⟩

def Robust (B : α → Site R3) (i j : α) (x N : R3) (V : Finset α)
    (P : (α → Site R3) → R3 → Prop) (t : ℝ) (v : R3) :=
  ContinuousAt (respond B i j x N t) v ∧ Pair B i j V (respond B i j x N t v) ∧
    P B (respond B i j x N t v)

theorem Base.margin (g : Base L i j x N) (a : Aim L i j x V v)
    (weak : ∀ l, (L l).score x ≤ (L i).score x)
    (openP : ∀ᶠ q : (α → Site R3) × R3 in 𝓝 (L,x), P q.1 q.2) :
    ∀ᶠ z : ℝ × R3 in 𝓝 (0,v), 0 < z.1 → inner ℝ (grad L i j x) z.2 = 0 →
      ∀ᶠ q : (α → Site R3) × R3 in 𝓝 (L,z.2), Robust q.1 i j x N V P z.1 q.2 := by
  have d := (show ContinuousAt (fun z : ℝ × R3 => (L,x+z.1 • z.2)) (0,v) by fun_prop).tendsto
  simp only [zero_smul,add_zero] at d
  have win : ∀ᶠ z : ℝ × R3 in 𝓝 (0,v), ∀ l ∈ V, l ≠ i → l ≠ j → 0 < z.1 →
      inner ℝ (grad L i j x) z.2 = 0 →
      (L l).score (respond L i j x N z.1 z.2) < (L i).score (respond L i j x N z.1 z.2) := by
    refine V.eventually_all.mpr fun l m => ?_
    by_cases li : l = i
    · exact Eventually.of_forall fun _ u => (u li).elim
    by_cases lj : l = j
    · exact Eventually.of_forall fun _ _ u => (u lj).elim
    exact (g.better (weak l) (a.gains l m li lj)).mono fun _ w _ _ => w
  filter_upwards [win,d.eventually (g.near openP).eventually_nhds] with z h r p u
  have f : Continuous (fun q : (α → Site R3) × R3 => (q.1,x+z.1 • q.2)) := by fun_prop
  have w := (f.continuousAt (x:=(L,z.2))).eventually r
  have c := r.self_of_nhds.1.comp (x:=(L,z.2)) (f:=fun q => (q.1,x+z.1 • q.2)) f.continuousAt
  have val (l : α) : ContinuousAt (fun q : (α → Site R3) × R3 =>
      (q.1 l).score (respond q.1 i j x N z.1 q.2)) (L,z.2) := by
    change ContinuousAt (fun q : (α → Site R3) × R3 =>
      (q.1 l).score (correct q.1 i j N (x+z.1 • q.2))) (L,z.2)
    simp only [Function.comp_def] at c
    unfold Site.score Site.station
    fun_prop
  have strict : ∀ᶠ q : (α → Site R3) × R3 in 𝓝 (L,z.2), ∀ l ∈ V, l ≠ i → l ≠ j →
      (q.1 l).score (respond q.1 i j x N z.1 q.2) < (q.1 i).score (respond q.1 i j x N z.1 q.2) := by
    refine V.eventually_all.mpr fun l m => ?_
    by_cases li : l = i
    · exact Eventually.of_forall fun _ v => (v li).elim
    by_cases lj : l = j
    · exact Eventually.of_forall fun _ _ v => (v lj).elim
    exact ((val l).eventually_lt (val i) (h l m li lj p u)).mono fun _ e _ _ => e
  filter_upwards [w,strict] with q b y
  refine ⟨?_,⟨b.2.1,y⟩,b.2.2⟩
  exact b.1.comp (x:=q.2) (f:=fun v => (q.1,x+z.1 • v)) (by fun_prop)

end
end Voronoi.Exposure
