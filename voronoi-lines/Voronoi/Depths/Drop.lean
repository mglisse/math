import Voronoi.Depths.Packing

/-!
# The drop in packing number when each record has a nearby companion
-/

namespace Voronoi.Depths

open Finset Branches
open scoped Classical
noncomputable section

variable {γ : Type} [PartialOrder γ]
variable {A R V U : Finset γ} {j : γ → ℤ} {F n k : ℕ} {a b c d v w : γ}
variable {G H L : ℤ} {f g : γ → γ}

/-- Deep records on well separated branches each have a companion
at intermediate distance. A coarse packing must miss many records. -/
theorem drop (τ : Tree γ F) (z : StrictAnti j) (h : 0 < G)
    (mem : ∀ v ∈ V, f v ∈ A) (other : ∀ v ∈ V, g v ∈ A)
    (sep : ∀ v ∈ V, ∀ w ∈ V, Close j (2*G) (f v) (f w) → v = w)
    (gap : ∀ v ∈ V, ¬ Close j (2*G) (f v) (g v))
    (near : ∀ v ∈ V, Close j (104*G) (f v) (g v)) :
    V.card + 2 * packing A j (256*G) ≤ 2 * packing A j G := by
  obtain ⟨R,s,l,d⟩ := maximum A j (256*G)
  let hit := fun v => ∃ a ∈ R, Close j G (f v) a
  have far : R.card + (V.filter (¬ hit ·)).card ≤ packing A j G := by
    refine augment (f:=f) h (by omega) s l (fun v i => mem v (mem_filter.mp i).1)
      (fun v i w k e => sep v (mem_filter.mp i).1 w (mem_filter.mp k).1
        (e.mono (by omega))) ?_
    exact fun _ i a m p => (mem_filter.mp i).2 ⟨a,m,p⟩
  have close : R.card + (V.filter hit).card ≤ packing A j G := by
    refine augment (f:=g) h (by omega) s l (fun v i => other v (mem_filter.mp i).1) ?_ ?_
    · intro v i w k e
      obtain ⟨m,a,u,p⟩ := mem_filter.mp i
      obtain ⟨n,b,y,q⟩ := mem_filter.mp k
      have l₁ := p.symm.add (near v m) τ z
      have l₂ := q.symm.add (near w n) τ z
      have eq := l _ u _ y (((l₁.add e τ z).add l₂.symm τ z).mono (by omega))
      subst b
      exact sep v m w n ((p.add q.symm τ z).mono (by omega))
    · intro v i b y e
      obtain ⟨m,a,u,p⟩ := mem_filter.mp i
      have eq := l _ u _ y (((p.symm.add (near v m) τ z).add e τ z).mono (by omega))
      subst b
      exact gap v m ((p.add e.symm τ z).mono (by omega))
  have split := card_filter_add_card_filter_not (s:=V) hit
  omega

/-- No ordering of the records or choice of a particular traversal is needed. -/
def Deep (j : γ → ℤ) (G : ℤ) (v a : γ) : Prop :=
  v ≤ a ∧ j v - 103*G ≤ j a ∧ j a ≤ j v - 99*G

def Double (A : Finset γ) (j : γ → ℤ) (G : ℤ) (v : γ) : Prop :=
  (∃ a ∈ A, Deep j G v a) ∧ (∃ b ∈ A, v ≤ b ∧ j v - 90*G ≤ j b)

theorem Deep.separate (τ : Tree γ F) (z : StrictAnti j)
    (m : Deep j G v a) (n : Deep j G w b)
    (sep : v = w ∨ j v = j w ∨ j v + 6*G ≤ j w ∨ j w + 6*G ≤ j v)
    (p : Close j (2*G) a b) : v = w := by
  obtain ⟨x,l,r,e,d⟩ := p
  obtain ⟨u,i,t⟩ := m
  obtain ⟨y,k,s⟩ := n
  have := z.antitone l
  have := z.antitone r
  have vl : v ≤ x := (τ.chain u l).resolve_right (fun v => by have := z.antitone v; omega)
  have wl : w ≤ x := (τ.chain y r).resolve_right (fun w => by have := z.antitone w; omega)
  have same : j v = j w := by rcases sep with rfl|e|q|q <;> first | rfl | omega
  rcases (τ.chain vl wl) with a|a
  · exact a.eq_or_lt.resolve_right fun f => (z f).ne same.symm
  · exact (a.eq_or_lt.resolve_right fun f => (z f).ne same).symm

theorem spaced (τ : Tree γ F) (z : StrictAnti j) (h : 0 < G)
    (test : ∀ v ∈ V, Double A j G v)
    (space : ∀ v ∈ V, ∀ w ∈ V, j v = j w ∨ j v + 6*G ≤ j w ∨ j w + 6*G ≤ j v) :
    V.card + 2 * packing A j (256*G) ≤ 2 * packing A j G := by
  choose! f ma da using (fun v i => (test v i).1)
  choose! g mb db using (fun v i => (test v i).2)
  refine drop τ z h ma mb
    (fun v i w k => Deep.separate τ z (da v i) (da w k) (.inr (space v i w k))) ?_ ?_
  · intro v i e
    obtain ⟨a,u,w,l,_⟩ := e
    have := z.antitone w
    have := (da v i).2.2
    have := (db v i).2
    omega
  · intro v i
    obtain ⟨a,b,_⟩ := da v i
    obtain ⟨c,d⟩ := db v i
    exact ⟨v,a,c,by omega,by omega⟩

end
end Voronoi.Depths
