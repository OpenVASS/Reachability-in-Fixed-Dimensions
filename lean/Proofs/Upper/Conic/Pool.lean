import Proofs.Upper.Conic.Offer

namespace VASS.Ordinary.Travel.Pool

open Linear Linear.Ordered Finset

variable {d n L V M E p K B U N D : ℕ} {G H w u r b : List (Arc d)}
    {S : Finset (Fin d)} {x : Row d} {v : Stock d} {P : Pool d n}

theorem pack (h : Conic (Short G S p x B V K U E) v)
    (hv : BoundUpdates G V) (hb : B ≤ U) :
    ∃ n ≤ d, ∃ P : Pool d n, P.Plans v ∧ P.Valid G S p x (B*V) V K U E := by
  obtain ⟨n,hn,c,a,hc,ha,he⟩ := few_terms _ _ h
  unfold Short at hc
  choose b w hg hf hw hu hr using hc
  refine ⟨n,by simpa [Stock,Module.finrank_pi] using hn,⟨fun z => effect (b z),w⟩,
    ⟨a,ha,?_⟩,⟨?_,fun z => (hg z).zero,?_,hw,hu,hr⟩⟩
  · exact Eq.trans (sum_congr rfl fun z _ => congrArg (fun y => a z • y) (hf z)) he
  · intro z i
    exact (effect_bound (hg z).sub i _ (fun _ h => hv _ h i)).trans
      (Nat.mul_le_mul_right _ (hg z).length)
  · exact fun z => ⟨b z,{hg z with length := (hg z).length.trans hb},rfl⟩

theorem pool_rule : PoolRule := by
  intro d G S p x v L V M E hl hv hx ho K U
  exact ⟨multiplier_pos ..,pack (options hl hv hx ho) hv (Nat.le_add_right ..)⟩

end VASS.Ordinary.Travel.Pool
