import Voronoi.AngularScale.Scene

/-!
# Read the selected witnesses back on the original labels
-/

namespace Voronoi.AngularScale

open Finset Exponent Exponent.Count Exponent.Nearest Angular AngularCount
open scoped Classical
noncomputable section

variable {E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m n q B : ℕ} {a b c d i j h l y z : α} {F G : α → α → Prop}
variable {V : Finset α} {left : α → Prop} {L : α → Site E} {f : Frame E}
variable {ε K θ r x t : ℝ} {H X w : α → α → ℝ} {T : Fin m → ℝ}

variable {C M δ σ : ℝ} {D : α → α → Prop}

theorem extract [Nonempty α]
    (k : Tune C K M ε δ σ) (ok : Chosen G left V f L θ C ε)
    (simple : Layers.Simple G) (inj : Set.InjOn (statistic f L θ) (V : Set α))
    (sub : ∀ ⦃i j⦄, D i j → edge G left V i j) :
    ∃ H X, Scene D f L ε K θ H X := by
  obtain ⟨S,R,W,sel,back⟩ := ok.select simple inj
  let Z := statistic f L θ
  let P := Angular.labels G left V Z
  have lab ⦃i j⦄ (e : D i j) : P (Z i) (Z j) :=
    ⟨i,(sub e).1,j,(sub e).2.1,(sub e).2.2.1,(sub e).2.2.2,rfl,rfl⟩
  have mem ⦃i⦄ (e : live D i) : i ∈ V := by
    obtain ⟨j,f|f⟩ := e
    · exact (sub f).1
    · exact (sub f).2.1
  have act ⦃i⦄ (e : live D i) : Active P (Z i) := by
    obtain ⟨j,f|f⟩ := e
    · exact left_active (lab f)
    · exact right_active (lab f)
  have read ⦃i⦄ (e : live D i) : S (Z i) = L i := back _ (mem e)
  have ht : θ ∈ Set.Icc (θ/4) (4*θ) :=
    ⟨by linarith only [ok.pos],by linarith only [ok.pos]⟩
  refine ⟨fun i j => R (Z i) (Z j) θ,fun i j => W (Z i) (Z j) θ,
    ok.pos,by linarith only [ok.pos,ok.size],
    fun _ _ i j => inj (mem i) (mem j),fun _ _ e => sel.orient _ _ (lab e),
    fun _ i => ok.near _ (mem i),fun _ _ i j => ok.transU _ (mem i) _ (mem j) _ ht,
    fun _ _ i j => ok.transP _ (mem i) _ (mem j) _ ht,?_,?_,?_⟩
  · intro a b e
    have u := sel.center (lab e)
    refine ⟨u.pos,u.width,?_,?_,?_,?_⟩
    · rw [← read (fst e)]
      exact u.off _ (.inl rfl)
    · rw [← read (snd e)]
      exact u.off _ (.inr rfl)
    · rw [← read (fst e),← read (snd e)]
      exact u.tie
    · intro i g
      rw [← read g,← read (fst e)]
      exact u.wins (.inl rfl) (act g)
  · intro a b i j c ab ij e ac cb low
    have g : live D c := e.elim (fun v => v.symm ▸ fst ij) (fun v => v.symm ▸ snd ij)
    rw [← read g] at low
    exact sel.middle k (lab ab) (lab ij) (e.imp (congrArg Z) (congrArg Z)) ac cb low
  · intro a b c d ab cd ac cb bd
    exact sel.separated k (lab ab) (lab cd) ac cb bd

end
end Voronoi.AngularScale
