import Proofs.Upper.ZeroGain.Alternative
import Proofs.Upper.ZeroGain.Auxiliary
import Proofs.Upper.Native.Lists

/-! Iterate the price estimate on at most d coordinates. Each test
uses the same original G. The auxiliary stores produced in a failed
test are discarded before the next one. -/

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G H w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}

variable {l z X k n : ℕ}

theorem stages_mono (d L V X : ℕ) : Monotone (stages d L V X) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [stages]
  omega

def RestrictedHeight (G : List (Arc d)) (S U : Finset (Fin d)) (L V k : ℕ) :=
  ∀ (X r q : ℕ) w x, Walk G r w q → Legal S x w → (∀ i ∈ S, x i ≤ X) →
    Below (S \ U) x w (stages d L V X k)

theorem supply_stage (hg : Linked G p) (hl : G.length ≤ L) (hv : BoundUpdates G V)
    (hn : Native G l z) (hs : U ⊆ S) (hu : U.card ≤ n) (hk : k+n ≤ d)
    (hb : RestrictedHeight G S U L V k) :
    ∃ F ⊆ S, ∃ cs, Supply G p (S \ F) F cs ∧ cs.flatten.length + cs.length ≤ nativeSize d l z ∧
      RestrictedHeight G S F L V d := by
  induction n generalizing k U
  all_goals
    rcases zero_alternative G p L V (S \ U) U hl hv with hgain | ⟨f,hf⟩
    · obtain ⟨cs,hc,ht⟩ := product_gain _ _ _ _ _ _ hn hgain
      refine ⟨U,hs,cs,hc,ht,?_⟩
      intro X r q w x hw he hx u v e i hi
      exact (hb X r q w x hw he hx u v e i hi).trans
        (Int.ofNat_le.mpr (stages_mono _ _ _ _ (show k ≤ d by omega)))
    obtain ⟨i,hi⟩ := hf.active
    have hm : i ∈ U := Classical.byContradiction fun h => hi.ne' (hf.supported i h)
    have hc := Finset.card_erase_of_mem hm
    have hp : 0 < U.card := Finset.card_pos.mpr ⟨i,hm⟩
    try omega
  rename_i n ih
  refine ih (k := k+1) (U := U.erase i) ((Finset.erase_subset ..).trans hs)
    (by omega) (by omega) ?_
  intro X r q w x hw he hx u v e j hj
  have ht := hb X r q w x hw he hx
  rw [stages]
  by_cases hj' : j = i
  · subst j
    have h' := hf.prefix_bound hg hl hv Finset.sdiff_subset hs hi hw he hx ht u v e
    omega
  · have h' := ht u v e j (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hj).1,
      fun h => (Finset.mem_sdiff.mp hj).2 (Finset.mem_erase.mpr ⟨hj',h⟩)⟩)
    omega

theorem component_supply : ComponentSupply := by
  intro d G p L V l z S hg hl hv hn
  have hd : S.card ≤ d := (Finset.card_le_univ _).trans (Fintype.card_fin _).le
  exact supply_stage hg hl hv hn (Finset.Subset.refl S) hd (k := 0) (by omega)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ hi => by simp at hi)

end VASS.Ordinary.Travel
