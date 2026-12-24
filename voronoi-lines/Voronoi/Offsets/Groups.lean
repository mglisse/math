import Voronoi.Runs.Erase
import Voronoi.Offsets.Project

/-!
# Naming groups of nearby contacts using the existing records
-/

namespace Voronoi.Offsets

open Finset
open scoped Classical
noncomputable section

variable {ι β α : Type} {L D : ι → ℝ} {M : Finset ι}
variable {K A B C : ℝ} {p q r : ℕ}

/-- The selected indices are consecutive. Groups with different
indices of the same parity have very different values of L. -/
structure Groups (L D : ι → ℝ) (M : Finset ι) (K : ℝ) (n : ℕ) (g : ι → ℕ) : Prop where
  bound : ∀ i ∈ M, g i < n
  close : ∀ i ∈ M, ∀ j ∈ M, g i = g j → L i ≤ D j
  apart : ∀ i ∈ M, ∀ j ∈ M, g i + 2 ≤ g j → K*L i < L j

/-- Each mark's interval [L,D] contains one of the recorded numbers.
At most that many groups are needed. -/
theorem groups (pk : 1 ≤ K) (small : ∀ i ∈ M, K*L i ≤ D i)
    (pos : ∀ i ∈ M, 0 < L i)
    (S : Finset ℝ) (meet : ∀ i ∈ M, ∃ h ∈ S, L i ≤ h ∧ h ≤ D i) :
    ∃ n ≤ S.card, ∃ g, Groups L D M K n g ∧
       ∀ j ∈ M, 1 ≤ g j → ∃ w ∈ M, D w < L j := by
  induction M using Finset.strongInductionOn generalizing S with
  | _ M ih =>
    rcases M.eq_empty_or_nonempty with h|h
    · subst M
      exact ⟨0,Nat.zero_le _,fun _ => 0,⟨by simp,by simp,by simp⟩,by simp⟩
    obtain ⟨z,mz,minD⟩ := M.exists_min_image D h
    obtain ⟨s,a,_,hi⟩ := meet z mz
    let V := M.filter fun i => D z < L i
    have mem (i) : i ∈ V ↔ i ∈ M ∧ D z < L i := mem_filter
    have sub : V ⊆ M := filter_subset _ _
    have skip : z ∉ V := by
      have u := le_mul_of_one_le_left (pos z mz).le pk
      exact fun q => (mem z |>.mp q).2.not_ge (u.trans (small z mz))
    have strong : V ⊂ M := ⟨sub,fun c => skip (c mz)⟩
    have hit (i) (mi : i ∈ V) : ∃ h ∈ S.erase s, L i ≤ h ∧ h ≤ D i := by
      obtain ⟨t,tS,lo,up⟩ := meet i (sub mi)
      have v : s < t := hi.trans_lt (((mem i).mp mi).2.trans_le lo)
      exact ⟨t,mem_erase.mpr ⟨v.ne',tS⟩,lo,up⟩
    obtain ⟨n,b,g,p,e⟩ := ih V strong (fun i t => small i (sub t))
      (fun i t => pos i (sub t)) (S.erase s) hit
    let G := fun i => if i ∈ V then g i + 1 else 0
    have rest (i) (mi : i ∈ M) (l : i ∉ V) : L i ≤ D z :=
      le_of_not_gt (fun k => l ((mem i).mpr ⟨mi,k⟩))
    refine ⟨n+1,b.trans_lt (card_erase_lt_of_mem a),G,⟨?_,?_,?_⟩,?_⟩
    · intro i _
      unfold G
      split
      · next h => exact Nat.succ_lt_succ (p.bound _ h)
      · exact Nat.succ_pos _
    · intro i mi j mj eq
      by_cases u : i ∈ V
      · by_cases v : j ∈ V
        · exact p.close _ u _ v (by simpa [G,u,v] using eq)
        · simp [G,u,v] at eq
      · exact (rest i mi u).trans (minD j mj)
    · intro i mi j _ sep
      by_cases v : j ∈ V
      · by_cases u : i ∈ V
        · apply p.apart i u j v
          simp only [G,if_pos u,if_pos v] at sep
          omega
        · have step : 1 ≤ g j := by
            simp only [G,if_neg u,if_pos v] at sep
            omega
          obtain ⟨w,q,r⟩ := e j v step
          apply lt_of_le_of_lt _ r
          exact (mul_le_mul_of_nonneg_left ((rest i mi u).trans ((mem w).mp q).2.le)
            (by linarith only [pk])).trans (small w (sub q))
      · simp [G,v] at sep
    · intro j _ ge
      by_cases v : j ∈ V
      · exact ⟨z,mz,((mem j).mp v).2⟩
      · simp [G,v] at ge

end
end Voronoi.Offsets
