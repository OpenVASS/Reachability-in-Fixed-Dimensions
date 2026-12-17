import Proofs.Upper.ReadingFloor.Boundaries

/-! The floor pays for all omitted coordinates at once in the case of low readings on the whole face. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Greedy Greedy.Marks Redemption

variable {d P a b n k e p q : ℕ} {G : List (Arc d)} {C : Chunk d}
    {T S J : Finset (Fin d)} {H : Space d} {L K c l z : ℕ} {s : ℕ → ℝ} {μ R : ℕ → ℕ}
    {x : Stock d} {u v t w : List (View d P)} {V : View d P}
    {β : ℝ} {Ω : Finset (Letter d P)}
    {cs ds es us vs : List (Visit d P)} {W : Visit d P} {A α δ : ℝ}

theorem covered_face : CoveredFace := by
  obtain ⟨c,l,hs⟩ := side_request
  obtain ⟨z,hz⟩ := boundary_floor
  refine ⟨c,l,z,?_⟩
  intro d P n K L a b G C H T S μ R p q Ω x us W vs bs A β α U B cs k
    hg hsmall hrank hpos hk hret test hr hl hu hfee hv hn huse h₁ h₂ hx hp hf hlow
    hc ha had hab hraised
  let fee := sideFee K (elementary l (d+L))
  let δ := ((us.length+(W::vs).length:ℕ):ℝ) * (fee * ((d:ℝ)*α))
  have hcap := cap_of_ceiling hc ha
  have hδ : δ ≤ B := by
    have hle : us.length+(W::vs).length ≤ n := by
      simpa only [List.length_append] using ((List.IsPrefix.length_le
        (List.prefix_append (us++W::vs) bs)).trans hn)
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity)).trans hab
  have hroom : RoomAt T S x cs δ := by
    intro v hv' i hi
    exact hδ.trans (hz G C H T S x cs A β hg hsmall hv hx hlow hp hf
      v hv' ((hcap _ hv').trans had) i hi)
  have h₀ : ∀ i ∈ T \ S, δ ≤ x i :=
    fun i hi => by simpa using hroom [] List.nil_prefix i hi
  have hs' : rankOn U S ≤ 2 := by
    have h : rankOn U S + 1 = rankOn U T := hlow.rank
    omega
  obtain ⟨v,hv',hn',hv''⟩ := hpos
  have hav : ∃ v ∈ U, Available S v :=
    ⟨v,hv',hn',fun _ hi => hv'' _ (hlow.subset hi)⟩
  change Visits G C a b ((us++W::vs)++bs) at hv
  obtain ⟨i,hvi,hvb⟩ := hv.divide
  obtain ⟨j,hvj,hvw⟩ := hvi.divide
  have heq := hvw.bounds.1
  subst j
  have hlen : us.length ≤ n := by
    unfold cs at hn
    simp only [List.length_append] at hn
    omega
  have hcap' : MassCap S x (us++W::vs) (d*α) :=
    fun _ h => hcap _ (List.prefix_append_of_prefix h)
  exact hs G C H T S μ R p q Ω x us W vs bs (d*α) hg hsmall hlow.subset hs' hlow.rank
    hav hlow.positive hk (fun J _ => hret J) test hr hl hu hfee hvj hvw hvb hlen huse
    h₁ h₂ hx hp hcap' h₀ (room_last hroom) hraised

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
