import Statements.PackPeaks
import Proofs.Upper.PackVisits.Theorem

/-! Split at the earliest requested cut. Equal cuts and
empty intervals need no separate conventions. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection

variable {d P L M a b c e h i j k l n r X M' h' n' : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R D : Finset (Fin d)}
    {x y z : Stock d} {p q m t : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}

namespace Plain

variable {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}
variable {u v w : List (Stock d)} {s : Stock d} {us vs : List (Visit d P)} {I : Letter d P}
variable {es gs : List (Visit d P)} {Ω : Finset (Letter d P)} {N Q : ℕ}

theorem pack_peaks : PackPeaks := by
  intro d P a b n G A cs T f hv hp hb hf
  induction T using Finset.strongInductionOn generalizing a cs f with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl|hn
    · obtain ⟨ds,hd,hl⟩ := pack_visits G A cs hv hp hb
      exact ⟨ds,hd,by simpa using hl,by simp⟩
    obtain ⟨i,hi,hm⟩ := T.exists_min_image (fun i => (f i).length) hn
    let g := fun j => (f j).drop (f i).length
    have he (j) (hj : j ∈ T) : f i ++ g j = f j := by
      have h : (f j).take (f i).length = f i := by
        calc
          _ = (cs.take (f j).length).take (f i).length :=
            congrArg _ (List.prefix_iff_eq_take.mp (hf j hj))
          _ = f i := by
            rw [List.take_take,min_eq_left (hm _ hj)]
            exact (List.prefix_iff_eq_take.mp (hf i hi)).symm
      exact (congrArg (· ++ g j) h.symm).trans (List.take_append_drop _ _)
    obtain ⟨vs,hvs⟩ := hf i hi
    subst cs
    have hg : ∀ j ∈ T.erase i, g j <+: vs := by
      intro j hj
      have hj' := Finset.mem_of_mem_erase hj
      apply (List.prefix_append_right_inj (f i)).mp
      rw [he j hj']
      exact hf j hj'
    obtain ⟨u,h₁,h₂⟩ := hv.divide
    obtain ⟨p₁,p₂⟩ := hp.divide
    obtain ⟨b₁,b₂⟩ := hb.split
    obtain ⟨us,hu,hl⟩ := pack_visits _ _ _ h₁ p₁ b₁
    obtain ⟨ds,hd,hd',hs⟩ := ih _ (Finset.erase_ssubset hi) vs g h₂ p₂ b₂ hg
    refine ⟨_,hu.append hd,?_,?_⟩
    · rw [Finset.card_erase_add_one hi] at hd'
      rw [List.length_append,Nat.succ_mul]
      omega
    intro j hj
    by_cases hij : j = i
    · subst j
      exact ⟨_,List.prefix_append us ds,hu.word⟩
    obtain ⟨qs,hq,hq'⟩ := hs j (Finset.mem_erase.mpr ⟨hij,hj⟩)
    exact ⟨us++qs,(List.prefix_append_right_inj us).mpr hq,
      by rw [← he j hj,moves_append,moves_append,hu.word,hq']⟩

end Plain
end VASS.Ordinary.Raw.Terminal.Redemption
